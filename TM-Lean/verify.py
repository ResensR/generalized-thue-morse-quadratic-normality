"""Lean 4.37.1 verification. Python >=3.10. See README.md."""
from pathlib import Path
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import os
import re
import subprocess as sp
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ.setdefault("LEAN_NUM_THREADS", "2")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--external", action="store_true", help="export all audited declarations for Con-Leche and Con-Ron")
parser.add_argument("--mathlib", type=Path, help="path to a Mathlib v4.37.1 checkout with built dependencies")
parser.add_argument("--packages", type=Path, help="optional Lake manifest override for local Mathlib dependencies")
parser.add_argument("--jobs", type=int, default=2, help="parallel Lean processes")
parser.add_argument("--extra-std", action="store_true", help="additional checkers on the Std-only subproject")
args = parser.parse_args()
if not args.mathlib:
    parser.error("The main theorem requires --mathlib PATH (see README.md).")
if args.jobs < 1:
    parser.error("--jobs must be positive")

def run(*cmd, capture=False, **kwargs):
    print("+", *cmd[:6], "..." if len(cmd) > 6 else "", flush=True)
    proc = sp.run(cmd, check=True, capture_output=capture, **kwargs)
    if capture:
        return proc.stdout.decode()

def audit_modules(tag, env=None):
    hub = "ThueMorse" + tag
    modules = re.findall(r"^import (TM\w+)$", Path(hub+".lean").read_text(), re.M)
    audit = Path("Audit"+tag+".lean")
    names = re.findall(r"^#print axioms (\S+)$",audit.read_text(),re.M)
    decls = []
    for mod in modules:
        src = Path(mod+".lean").read_text()
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b",src):
            raise ValueError(f"Review {mod}")
        decls.extend(mod+"."+x for x in re.findall(r"^(?:@\[simp\] )?theorem ([\w.']+)",src,re.M))
    if names != decls or len(names) != len(set(names)):
        raise ValueError(f"Stale audit: {audit}")
    if env:
        def build(mod):
            run("lean","-o",str(out/(mod+".olean")),mod+".lean",env=env)
        graph = TopologicalSorter({m: [n for n in re.findall(r"^import (TM\w+)$",
                    Path(m+".lean").read_text(),re.M) if n in modules] for m in modules})
        graph.prepare()
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while graph.is_active():
                batch = graph.get_ready()
                list(pool.map(build, batch))
                graph.done(*batch)
        build(hub)
        report = run("lean",str(audit),capture=True,env=env)
    else:
        report = run("lake","env","lean",str(audit),capture=True)
    print(report,flush=True)
    rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",report,re.M)
    if len(rows)!=len(names) or {n for n,_ in rows} != set(names):
        raise SystemExit("Incomplete audit.")
    for name, axioms in rows:
        extra = set(axioms.split(", ")) - {"","propext","Classical.choice","Quot.sound"}
        if extra:
            raise SystemExit(f"{name}: unexpected axioms {extra}")
    print(tag or "Std","modules:",len(modules),"public theorems audited:",len(names),flush=True)
    return modules,names

all_modules = {f.stem for f in Path(".").glob("TM*.lean")}
expected = [m for tag in ("","Math") for m in re.findall(r"^import (TM\w+)$", Path("ThueMorse"+tag+".lean").read_text(),re.M)]
if sorted(all_modules) != sorted(expected):
    raise SystemExit("Stale import roots.")
run("lake","env","lean","--version")
run("lake","build")
modules,names = audit_modules("")
run("lake","env","leanchecker","--verbose",*modules,"ThueMorse")
if args.extra_std:
    # Locate the checkers in the same release as the project toolchain.
    binary = Path(run("lake","env","lean","--print-prefix",capture=True).strip()) / "bin"
    def exe(name):
        return str(binary / (name + (".exe" if os.name == "nt" else "")))
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp)/"public.ndjson"
        with file.open("wb") as out:
            run("lake","env","leanexport","ThueMorse","--",*names,stdout=out)
        print("Export bytes:",file.stat().st_size,flush=True)
        for name, flag in [("leanchecker","--from-export"),
                           ("leanchecker-paranoid","--from-export"),
                           ("lean4lean","--import")]:
            run(exe(name),flag,str(file))
        with file.open("rb") as inp:
            run(exe("nanoda_bin"),"nanoda.json",stdin=inp)
        for name in ("con-leche","con-ron"):
            run(exe(name),"--verified","--jobs=2",str(file))
if args.mathlib:
    lib = args.mathlib.resolve()
    if (lib/"lean-toolchain").read_text().strip() != Path("lean-toolchain").read_text().strip():
        raise ValueError("Mathlib checkout requires a different Lean release")
    lake = ["lake"]
    if args.packages:
        lake.append("--packages="+str(args.packages.resolve()))
    libpath = run(*lake,"env","printenv","LEAN_PATH",cwd=lib,capture=True).strip()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([str(out),str(root/".lake/build/lib/lean"),libpath])
        _,mathnames = audit_modules("Math",env)
        run("lean","Acceptance.lean",env=env)
        roots = ["TMMain.generated","TMMain.square","TMMain.classical_square",
                 "TMMain.uniform_iff","TMMain.count_iff","TMFull.marginals","TMFull.low_square"]
        if not set(roots) <= set(mathnames):
            raise SystemExit("A main theorem is missing from the axiom audit")
        if args.external:
            file = out / "all.ndjson"
            print("Exporting all audited theorems including", *roots, flush=True)
            with file.open("wb") as stream:
                run("leanexport","ThueMorseMath","ThueMorse","--",*mathnames,*names,env=env,stdout=stream)
            print("Export bytes:",file.stat().st_size,flush=True)
            for name in ("con-ron","con-leche"):
                run(name,"--verified",f"--jobs={args.jobs}",str(file))
print("All requested checks passed.",flush=True)
