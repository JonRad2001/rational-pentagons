"""Exact checks for four quartic examples. Run with Python 3.10+.

Tuples are in order of increasing powers. No floating-point tests, sampling
or local field decomposition software are used. See Background.md.
"""
from itertools import product


def require(condition):
    if not condition:
        raise ArithmeticError("quartic verification failed")


def remainder(a, monic):
    require(monic[-1] == 1)
    r = list(a)
    for k in range(len(a) - len(monic), -1, -1):
        leading = r[k + len(monic) - 1]
        for j, b in enumerate(monic):
            r[k + j] -= leading * b
    return tuple(r[:len(monic) - 1])


def prime(p):
    return p > 1 and all(p % i for i in range(2, p))


def check_irreducible(f, p):
    require(prime(p) and len(f) == 5 and f[-1] == 1)
    # A reducible quartic over a field has a divisor of degree 1 or 2.
    for degree in (1, 2):
        for c in product(range(p), repeat=degree):
            r = remainder(f, c + (1,))
            require(any(a % p for a in r))


def value(f, x):
    return sum(a * x**i for i, a in enumerate(f))


def valuation(x):
    require(x != 0)
    return (x & -x).bit_length() - 1


def check_degree_one(f, p, x):
    check_irreducible(f, p)
    derivative = tuple(i * f[i] for i in range(1, len(f)))
    val, slope = value(f, x), value(derivative, x)
    require(valuation(val) > 2 * valuation(slope))
    print("Hensel input", f, "irreducible mod", p, "x =", x, "F, F' =", val, slope)


def square(a, f):
    b = [0] * (2 * len(a) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(a):
            b[i + j] += u * v
    return remainder(b, f)


def main():
    check_degree_one((-5, -3, -8, -1, 1), 3, 1)
    check_degree_one((9, 3, -6, 9, 1), 13, 1)
    check_degree_one((-8, 6, -7, -9, 1), 7, 0)
    f = (5, 2, -6, -3, 1)
    check_irreducible(f, 2)
    a = (24, -23, -18, 5)
    b = (1, -9, -20, 5)
    s = tuple(x + y for x, y in zip(square(a, f), square(b, f), strict=True))
    require(s == (3 * 13**2, 0, 0, 0))
    require(13**2 + s[0] == 26**2)
    print("Unit triangle", f, "irreducible mod 2, A^2 + B^2 =", s)


if __name__ == "__main__":
    main()
