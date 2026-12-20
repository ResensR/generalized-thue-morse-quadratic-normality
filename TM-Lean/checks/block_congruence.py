"""Independent bounded cross-check of block bit order, using integer rows."""
from itertools import combinations, product

def read(signs, i, p):
    x, y = p
    for k in reversed(range(len(signs))):
        a = signs[k]
        x, y = (x+y, a*y) if (i >> k) & 1 else (a*x, x+y)
    return x, y

def lowbit(x):
    return x & -x

def main():
    n = 0
    for r in range(1, 6):
        for signs in product((2, -2), repeat=r):
            values = [[read(signs, i, p) for p in ((1,0), (0,1), (-2,3), (5,-4))]
                      for i in range(2**r)]
            for i, j in combinations(range(2**r), 2):
                for (x,y), (u,v) in product(values[i],values[j]):
                    if lowbit(x*v-y*u) != lowbit(i-j):
                        raise ArithmeticError((signs,i,j,x,y,u,v))
                    n += 1
    print("Block determinant valuations:", n)

if __name__ == "__main__":
    main()
