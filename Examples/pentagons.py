"""Find and independently check rational symmetric five-cycles with exact arithmetic.

Run with Python 3.10+ and no packages. The list T1 is taken from Theorem 3 of
Brouwer, Joe and Noble, Integers 24A (2024). An integral obstruction does not
imply a rational one. We search for rational points, never a proof by cutoff.
"""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import isqrt, gcd, lcm

T1 = (22, 58, 70, 82, 142, 190, 298, 330, 358, 382, 478, 658, 742, 862, 1222, 1978)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def scale(a, k):
    return tuple(k * x for x in a)


def sub(a, b):
    return add(a, scale(b, -1))


def square(a):
    return dot(a, a)


def triples(n):
    """Integer sphere modulo signed permutations."""
    for a in range(isqrt(n // 3) + 1):
        for b in range(a, isqrt((n - a*a) // 2) + 1):
            c = isqrt(n - a*a - b*b)
            if a*a + b*b + c*c == n:
                yield (a, b, c)


def signs(t):
    for a in sorted(set(permutations(t))):
        for eps in product((1, -1), repeat=3):
            yield tuple(x * s for x, s in zip(a, eps, strict=True))


def search(t, limit=51):
    """Pair two projections onto one axis to sum to 1/2."""
    for e in triples(t):
        found = {}
        for d in range(1, limit + 1, 2):
            for r in triples(t * d*d):
                if gcd(*r, d) != 1:
                    continue
                for a in signs(r):
                    ax = dot(e, a)
                    if not 0 < 2 * ax < t * d:
                        continue
                    x = Q(ax, t * d)
                    y = Q(1, 2) - x
                    f = scale(a, Q(1, d))
                    if y in found:
                        return e, f, found[y]
                    found[x] = f
    raise LookupError(f"Search bound exhausted for {t}")


def vertices(t, e, f, g):
    if not square(e) == square(f) == square(g) == t:
        raise ValueError("Wrong length")
    x, y = Q(dot(e, f), t), Q(dot(e, g), t)
    if not (x > 0 and y > 0 and x + y == Q(1, 2)):
        raise ValueError("Wrong projections")
    return ((0, 0, 0), f, add(f, g), add(f, scale(e, 2*y)), e)


def verify(t, pts):
    if len(pts) != 5 or len(set(pts)) != 5:
        raise ValueError("Repeated vertex")
    for i, j in combinations(range(5), 2):
        edge = square(sub(pts[i], pts[j])) == t
        if edge != ((j - i) in (1, 4)):
            raise ValueError("Missing edge or unexpected chord")
    for h in (pts[2], scale(add(pts[1], pts[3]), Q(1, 2))):
        if square(sub(h, pts[0])) != square(sub(h, pts[4])):
            raise ValueError("Fails a bisector condition")


def point(a):
    return "(" + ",".join(map(str, a)) + ")"


def show():
    print("t\taxis\tfirst step\tsecond step\tcommon denominator\tvertices")
    for t in T1:
        e, f, g = search(t)
        pts = vertices(t, e, f, g)
        verify(t, pts)
        denominator = lcm(*(x.denominator for p in pts for x in p))
        print(t, point(e), point(f), point(g), denominator, " ".join(map(point, pts)), sep="\t")


if __name__ == "__main__":
    show()
