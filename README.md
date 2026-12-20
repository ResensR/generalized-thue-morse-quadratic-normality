# Normality of quadratic values of generalized Thue–Morse constants

[Lean 4 project](TM-Lean/) · [Chinese proof](docs/Thue-Morse-normality-zh.md) · [English proof](docs/Thue-Morse-normality-en.md)

Start with `0`. At each step, append either the current word or its bitwise complement. Read the resulting infinite word as the fractional digits of $x_b$ in an integer base $b \ge 2$.

**The square $x_b^2$ is normal in base $b$ if and only if complements occur infinitely often.** The same equivalence holds for every polynomial of degree exactly two with rational coefficients. The gaps between complements can be arbitrarily long.

## Formal proof

[TMMain.lean](TM-Lean/TMMain.lean) proves the equivalence and the uniformity criterion. [TMFull.lean](TM-Lean/TMFull.lean) proves both marginals of Theorem 1. [Acceptance.lean](TM-Lean/Acceptance.lean) spells out the digit counts and limits. The joint distribution in Theorem 2 is not fully formalized.

## Verify locally

From the repository root, with Git, Python 3.10+ and elan installed, run

```bash
elan toolchain install leanprover/lean4:v4.37.1
git clone --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git mathlib4
(cd mathlib4 && lake exe cache get)
cd TM-Lean
python3 verify.py --mathlib ../mathlib4 --jobs 3 --external
```

The script checks the full project. A standalone `lake build` checks only the Std modules. See the [verification log](TM-Lean/verification.log) and [Chinese verification guide](TM-Lean/Verification-zh.md).

## License

Code and build files use [Apache 2.0](LICENSE). The manuscripts and documentation use [CC BY 4.0](docs/LICENSE-CC-BY-4.0.txt). Please credit the project contributors, link to the source and license, and indicate changes when adapting the text.
