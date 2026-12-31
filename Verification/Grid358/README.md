# Two symmetry tests at squared distance 358

[`Grid358.lean`](../../Grid358.lean) checks the two rows for 358 in [the denominator table](../../Examples/denominators.tsv). Write the vertices as $P_i/D$, where $D$ is a positive integer and $P_i$ are integer triples. Indices run cyclically from 0 to 4. Every squared side in numerator coordinates is $n=358D^2$. All four theorems are in the namespace `Grid358`.

| Theorem | What it checks |
| --- | --- |
| `thirds_checked` | On the grid $D=3$, five distinct vertices form an induced cycle and pass the Joe–Noble test. None of the five choices of closing edge gives a mirror, in either cyclic direction. |
| `over33_checked` | The row with $D=33$ gives a reflected induced cycle and also passes the Joe–Noble test. |
| `jn_minimum` | The least possible $D$ under the two bisector conditions is 3. |
| `mirror_minimum` | The least possible $D$ under plane reflection is 33. |

## How to see the difference

[Joe and Noble, p. 10, Step 1](https://arxiv.org/pdf/2303.09513v1#page=10) require $P_2$ and the midpoint of $P_1,P_3$ to be equidistant from $P_0,P_4$. The definition `JN` doubles the two midpoint distances before squaring. For a mirror the actual reflection across this bisector must send $P_i$ to $P_{4-i}$. With $e=P_4-P_0$, the definition `Mirror` clears the denominator in the reflection formula

$$
n(P_{4-i}-P_i)=(n-2e\cdot(P_i-P_0))e.
$$

The five numerators for $D=3$ are

```text
(0,0,0)  (37,-43,2)  (15,4,25)  (62,-18,48)  (19,19,50)
```

Their dot products with $e$ are $0,-14,1611,3236,3222$. Both bisector tests hold since $2\cdot1611=3222$ and $-14+3236=3222$. A reflection would require $P_3-P_1=(25,25,46)$ to be parallel to $e=(19,19,50)$. But $25\cdot50-46\cdot19=376$.

## What rules out smaller grids

The minima range over every placement and labeling. Only the two upper bounds use the displayed examples. Translate to $P_0=0$ and write $f,g,l,k$ for the successive steps ending at $e=P_4$. If $D$ is even, the three coordinate squares of each step sum to a multiple of four. Each coordinate is then even and we can halve the steps and $D$.

For either symmetry, set $x=e\cdot f=e\cdot k$, $y=e\cdot g=e\cdot l$, $h=f\cdot k$ and $j=g\cdot l$. Then $2(x+y)=n$ and $h-j=x-y$. The triangle obstruction from the base project excludes a dot product of $\pm n/2$ between vectors of squared norm $n$ on an odd grid.

* **JN.** On the unit grid put the larger height first. The two Gram determinants give perfect squares $(358-h)R$ and $(358-j)R$ with $R=358(358+h)-2x^2$. Substitute $y=179-x$ and $j=h+179-2x$. The finite check uses $90\le x\le357$, $x\ne179$ and $0\le358-h\le895-2x$. The excluded heights 179 and 358 force triangles.
* **Mirror.** Reflection implies $n(n+h)=2x^2$. Squarefreeness of 358 gives integers $a,b$ with $2x=358Da$, $2y=358Db$, $a+b=D$. Put $A=4D^2-a^2$, $B=4D^2-b^2$. The vectors $f-k$ and $g-l$ are perpendicular to $e$ and have squared norms $358A$ and $358B$. Their Gram determinant with $e$ forces $AB=q^2+358z^2$ for integers $q,z$. Exchanging the pairs gives $-D<a\le D/2$. For the 16 odd $D<33$, Lean checks all 376 pairs $(D,a)$ and every $0\le z\le\lfloor\sqrt{AB}/18\rfloor$, including zero.

The two bounded checks cover 119,794 pairs $(x,h)$ and 30,732 triples $(D,a,z)$ respectively. The kernel evaluates the former in blocks of at most 17 heights and the latter one denominator at a time. Only `batch` uses a larger elaboration budget of 2,500,000 heartbeats. The lemma `sq_bit` checks the bit mask in `squareTest` on every residue modulo 64.

## Reproduce

With the project's pinned dependencies and Mathlib cache, run from the project root

```sh
lake build EuclideanSpectrum
lake env python3 Verification/Grid358/verify.py
```

Use `python` on Windows if needed. The [local verifier](verify.py) compiles the new module into a temporary directory, runs Lean's kernel replay, then invokes [Check.lean](Check.lean). The [receipt](Receipt.txt) records both input hashes, the definitions, the theorem types and the axiom lists. The finite tests use kernel reduction. No Python searches or external certificates enter the proofs.
