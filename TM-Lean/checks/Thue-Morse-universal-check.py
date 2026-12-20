"""Finite checks for the universal normality manuscript. Run with Python 3.10+ without -O.

Only standard-library integer arithmetic is used. These are bounded checks,
not a proof of asymptotic normality. Each sign is fixed before branch choices.
"""
from collections import Counter
from itertools import product
from math import gcd


def signs(eps):
    return [
        1 - 2 * (sum(e < 0 for j, e in enumerate(eps) if (n >> j) & 1) % 2)
        for n in range(1 << len(eps))
    ]


def convolve(x, y, length):
    return [
        sum(x[i] * y[j - i] for i in range(j + 1)
            if i < len(x) and j - i < len(y))
        for j in range(length)
    ]


def check_pade():
    for u, v, w, z in product((-1, 1), repeat=4):
        t = signs((u, -1, v, w, z))
        f = convolve(t, t, 6)
        if v < 0:
            p, q = [9, 8*u, -16], [9, -10*u, 13]
        else:
            p, q = [9, 16*u, 4], [9, -2*u, 17]
        residue = [x - y for x, y in zip(convolve(f, q, 6), p + [0]*3)]
        assert residue == [0]*5 + [(-40 if v < 0 else -16)*u]
    print("Padé check: all 16 prefixes passed")


def step(x, y, a, branch):
    return (x + y, a*y) if branch else (a*x, x + y)


def check_blocks():
    count = 0
    for b in [2, 3, 6, 10, 15]:
        for eps in product((-1, 1), repeat=8):
            t = signs(eps)
            # Build both integers directly in high-to-low order, no recurrence.
            full = sum(x * b**n for n, x in enumerate(reversed(t)))
            for r in range(1, 5):
                height = len(t) >> r
                base = b**height
                part = sum(x * b**n for n, x in enumerate(reversed(t[:height])))
                high, low = divmod(part**2, base)
                prev = None
                for i in range(1 << r):
                    x, y = 0, 1
                    for j in range(r - 1, -1, -1):
                        x, y = step(x, y, 2*eps[len(eps)-r+j], (i >> j) & 1)
                    if prev is not None:
                        assert (prev[0]*y - x*prev[1]) % 2 == 1
                    prev = x, y
                    scale = base**i
                    den = scale * base
                    delta = (full**2 - (x*high + y*low)*scale) % den
                    assert min(delta, den - delta) <= 4 * 3**r * scale
                    count += 1
    print("Block readouts passed:", count)


def extremal(n, bound, rounds=60):
    """Return state count and first length guaranteeing at least 1/4 coverage.

    A support set is a bitmask. Merging equal sets with the same trailing run
    of pluses preserves all possible future supports. A doubly stochastic
    transition cannot shrink the support of a distribution.
    """
    q = n
    while q % 2 == 0:
        q //= 2
    space = [(i, j) for i in range(n) for j in range(n)
             if (n % 2 == 1 or (i+j) % 2 == 1) and gcd(i, j, q) == 1]
    index = {x: i for i, x in enumerate(space)}
    size = len(space)
    transitions = []
    for a in (-2, 2):
        table = []
        columns = Counter()
        for x, y in space:
            choices = [index[tuple(w % n for w in step(x, y, a, c))]
                       for c in (0, 1)]
            columns.update(choices)
            table.append((1 << choices[0]) | (1 << choices[1]))
        assert len(columns) == size and set(columns.values()) == {2}
        transitions.append(table)
    if size <= 4:
        return size, 0
    states = [{1 << i for i in range(size)}] + [set() for _ in range(bound - 1)]
    for turn in range(1, rounds + 1):
        nxt = [set() for _ in range(bound)]
        for trailing, collection in enumerate(states):
            for bits in collection:
                for choice in range(1 + (trailing < bound - 1)):
                    remaining, result = bits, 0
                    while remaining:
                        bit = remaining & -remaining
                        result |= transitions[choice][bit.bit_length() - 1]
                        remaining ^= bit
                    if 4 * result.bit_count() < size:
                        nxt[choice * (trailing + 1)].add(result)
        states = nxt
        if not any(states):
            return size, turn
    raise RuntimeError(f"Modulus {n}: unresolved after {rounds} steps")


def check_kernels():
    # Enumerate column actions as functions on the whole grid. Composition
    # counts multiplicities, including paths that end at the same point.
    for e in range(1, 7):
        n = 1 << e
        grid = list(product(range(n), repeat=2))
        exact = [i for i, (u, v) in enumerate(grid) if (u | v) & 1]
        maps = {
            a: [(n*((a*u + v) % n) + v, n*u + ((u + a*v) % n))
                for u, v in grid] for a in (-2, 2)
        }
        for word in product((-2, 2), repeat=e):
            hits = [1] + [0]*(n*n - 1)
            for a in reversed(word):
                hits = [hits[left] + hits[right] for left, right in maps[a]]
            assert max(hits[i] for i in exact) == 1
        print("Column kernel passed at depth", e)



def cyclic_pair(b, length, value, j):
    """Numerators and common denominator for the lifted two-torus point."""
    base = b**length
    den = (base - 1)**2
    unit = pow(b, -j, den)
    return (pow(b, length - j, den) * value**2 % den,
            -unit * value**2 % den, den)


def check_lifts():
    count = 0
    for b in (2, 3, 4, 6, 10):
        for k in range(6):
            length = 1 << k
            for eps in product((-1, 1), repeat=k):
                word = signs(eps)
                value = sum(x * b**i for i, x in enumerate(reversed(word)))
                base = b**length
                for j in range(1, length + 1):
                    x, y, den = cyclic_pair(b, length, value, j)
                    xn, yn, dn = cyclic_pair(b, length*2, value*(base-1), j)
                    xa, ya, da = cyclic_pair(b, length*2, value*(base-1), j+length)
                    for old, new, div in ((-2*x+y, xn, dn), (y, yn, dn),
                                          (x, xa, da), (x-2*y, ya, da)):
                        delta = (old*div - new*den) % (div*den)
                        assert min(delta, div*den-delta)*b**j <= 20*div*den
                    for copies in (2, 4, 8):
                        newval = value * ((base**copies-1)//(base-1))
                        for d in range(copies):
                            xs, ys, ds = cyclic_pair(b, length*copies, newval,
                                                    j+d*length)
                            xx = x+(copies-1-d)*(x+y)
                            yy = y+d*(x+y)
                            assert (xx*ds-xs*den) % (den*ds) == 0
                            assert (yy*ds-ys*den) % (den*ds) == 0
                            count += 1
    print("Exact periodic lift comparisons:", count)


def check_ratios():
    count = 0
    for e in range(1, 9):
        mod = 1 << e
        for signs_word in product((-2, 2), repeat=e):
            witnesses = {}
            directions = {}
            for choices in product((0, 1), repeat=e):
                x, y = 1, 0
                for a, branch in zip(signs_word, choices):
                    x, y = step(x, y, a, branch)
                direction = (x*pow(x+y, -1, mod)) % mod
                assert direction not in directions
                directions[direction] = choices
                u, v = 1, 1
                for a, branch in zip(reversed(signs_word), reversed(choices)):
                    u, v = (u, u+a*v) if branch else (a*u+v, v)
                ratio = (u*pow(v, -1, mod)) % mod
                fixed = tuple(c for i, c in enumerate(choices)
                              if i >= e-3 or signs_word[i] > 0)
                assert (fixed, ratio) not in witnesses
                witnesses[fixed, ratio] = choices
                count += 1
    print("Column separation and row directions:", count)


def check_resonance():
    for x, y in product(range(-63, 64), repeat=2):
        if gcd(x, y) != 1:
            continue
        reachable = (x-y) % 4 == 0
        if not reachable:
            for a, branch in product((-2, 2), (0, 1)):
                u, v = step(x, y, a, branch)
                while u % 2 == v % 2 == 0:
                    u, v = u//2, v//2
                assert (u-v) % 4
            continue
        while x != y:
            branch = int(abs(x) > abs(y))
            old = max(abs(x), abs(y))
            for a in (-2, 2):
                u, v = step(x, y, a, branch)
                if (u-v) % 8 == 0:
                    x, y = u//2, v//2
                    break
            assert max(abs(x), abs(y)) < old
    print("Primitive row resonance through height 63 passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Re-run without -O to enable assertions.")
    check_pade()
    check_blocks()
    print("modulus, state count, first uniform length (R=3)")
    for modulus in [3, 4, 6, 9, 10, 12, 15, 18, 20, 24, 30, 36, 48]:
        print(modulus, *extremal(modulus, 3))
    check_kernels()
    check_lifts()
    check_ratios()
    check_resonance()
