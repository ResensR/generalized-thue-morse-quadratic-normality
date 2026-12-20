from pathlib import Path
def stage(mask):
    w="0"
    for op in mask:
        w += w.translate(str.maketrans("01","10")) if op=="F" else w
    return w
examples=["CCC","CCF","FCC","FFF"]
for mask in examples:
    words = [stage(mask[:i]) for i in range(4)]
    line = " → ".join(chr(96)+w+chr(96) for w in words)
    assert line in Path("Thue-Morse-opening-zh.md").read_text()
    print(mask, words)
s=stage("F"*6)
z=int(s)
p=10**(2*len(s)-24)
q=z*z//p
assert q==(z+1)**2//p
a=Path("Thue-Morse-opening-zh.md").read_text()
assert f"{q:024d}" in a and s[:24] in a
print(s[:24], f"{q:024d}")
