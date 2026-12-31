"""Verify the finite minima in denominators.tsv. See denominators.md for the proof."""

import csv
import re
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, isqrt
from pathlib import Path

T1 = (22, 58, 70, 82, 142, 190, 298, 330, 358, 382, 478, 658, 742, 862, 1222, 1978)
KINDS = ("free", "JN", "mirror")
DATA = Path(__file__).with_suffix(".tsv")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def add(u, v):
    return tuple(x+y for x, y in zip(u, v, strict=True))


def sub(u, v):
    return tuple(x-y for x, y in zip(u, v, strict=True))


def point(field):
    match = re.fullmatch(r"\((-?\d+),(-?\d+),(-?\d+)\)", field)
    require(match, f"Invalid integer triple {field!r}")
    return tuple(map(int, match.groups()))


def check_vertices(t, D, P, kinds):
    """All coordinates here are numerators. The distinguished edge is P4 P0."""
    where = f"t={t}, D={D}"
    require(P[0] == (0, 0, 0) and len(set(P)) == 5, f"{where}: anchor or vertex error")
    require(D > 0 and gcd(D, *(c for v in P for c in v)) == 1, f"{where}: denominator")
    n = t*D*D
    for i, j in combinations(range(5), 2):
        v = sub(P[i], P[j])
        require((dot(v, v) == n) == (j-i in (1, 4)), f"{where}: pair {i},{j}")

    e = P[4]
    if "JN" in kinds or "mirror" in kinds:
        require(2*dot(e, P[2]) == n == dot(e, add(P[1], P[3])), f"{where}: bisectors")
    if "mirror" in kinds:
        for i, v in enumerate(P):
            shift = n - 2*dot(e, v)
            require(all(n*x == shift*y for x, y in zip(sub(P[4-i], v), e, strict=True)),
                    f"{where}: reflection at P{i}")


def witnesses():
    claims = {t: {} for t in T1}
    with DATA.open(encoding="utf-8", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t")
        require(next(rows) == "t minima D P0 P1 P2 P3 P4".split(), "Unexpected TSV header")
        for row in rows:
            require(len(row) == 8, f"Malformed row {rows.line_num}")
            t, D = int(row[0]), int(row[2])
            kinds = row[1].split(",")
            require(t in claims, f"Unexpected t={t}")
            check_vertices(t, D, tuple(map(point, row[3:])), kinds)
            for kind in kinds:
                require(kind in KINDS and kind not in claims[t], f"Invalid or repeated {t}/{kind}")
                claims[t][kind] = D
    for t, values in claims.items():
        require(set(values) == set(KINDS), f"Missing minimum at t={t}")
    return claims


def integral_walk(t):
    """Test e = (f + g) + (k + l) for five steps of squared norm t."""
    axes = []
    for x in range(isqrt(t//3) + 1):
        for y in range(x, isqrt((t-x*x)//2) + 1):
            z = isqrt(t-x*x-y*y)
            if x*x + y*y + z*z == t:
                axes.append((x, y, z))
    require(axes, f"No integral reference vector at t={t}")
    steps = {v for axis in axes for u in permutations(axis)
             for v in product(*[(c, -c) for c in u])}
    sums = {add(u, v) for u, v in combinations_with_replacement(steps, 2)}
    return any(sub(e, w) in sums for e in axes for w in sums)


def factors(n):
    exponents = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            exponents[p] = exponents.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        exponents[n] = 1
    return exponents


def divisors(n):
    values = [1]
    for p, r in factors(n).items():
        values = [v*p**j for v in values for j in range(r+1)]
    return values


def perpendicular(t, R):
    """Necessary local tests for perpendicular rational vectors of norms squared t, R."""
    powers = factors(R)
    for p in (powers.keys() | factors(t).keys()) - {2}:
        j = powers.get(p, 0)
        if t % p == 0:
            unit = -(R // p**j)
            if j % 2:
                unit *= t // p
        elif j % 2:
            unit = -t
        else:
            continue
        if pow(unit, (p-1)//2, p) != 1:
            return False
    return True


def mirror_possible(t, D):
    """Keep even the zero-volume boundary. No coprimality restriction on a, D."""
    for a in range(-D, 2*D, 2):
        b = D-a
        A, B = 4*D*D-a*a, 4*D*D-b*b
        if not perpendicular(t, A):
            continue
        H = A*B//4
        for z in range(isqrt(H//t) + 1):
            q2 = H-t*z*z
            if isqrt(q2)**2 == q2:
                return True
    return False


def nonmirror_possible(t, D):
    """Necessary tests for JN with f + k not parallel to e."""
    n = t*D*D
    for d in divisors(15*(n//2)**2):
        if d >= 2*n or not perpendicular(t, 2*d):
            continue
        limit = isqrt((2*n-1)//d)
        for a in range(limit):
            for b in range(a+1, limit+1, 2):
                area2 = 4*n*n - 2*n*d*a*a - (n//2 + d*(b*b-a*a))**2
                c2, rem = divmod(area2, 2*d)
                if rem == 0 and c2 > 0 and isqrt(c2)**2 == c2:
                    return True
    return False


def main():
    claims = witnesses()
    print("   t  free    JN  mirror")
    for t in T1:
        require(t % 4 == 2 and max(factors(t).values()) == 1, f"Invalid input t={t}")
        free, jn, mirror = (claims[t][kind] for kind in KINDS)
        require(free == 3 and not integral_walk(t), f"Check free minimum at t={t}")

        # The verified mirror witness supplies a finite upper bound for both searches.
        first = next((D for D in range(1, mirror+1, 2) if mirror_possible(t, D)), None)
        require(first == mirror, f"Check mirror minimum at t={t}, first candidate {first}")
        first = next((D for D in range(1, mirror, 2) if nonmirror_possible(t, D)), mirror)
        require(first == jn, f"Check JN minimum at t={t}, first candidate {first}")
        print(f"{t:4}  {free:4}  {jn:4}  {mirror:6}")
    print(f"Verified {len(T1)*len(KINDS)} minima.")


if __name__ == "__main__":
    main()
