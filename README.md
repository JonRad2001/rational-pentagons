# Symmetric pentagons and induced cycles in rational three-space

[Mathematical preprint](Paper/Pentagons.pdf) · [Lean statements](EuclideanSpectrum.lean) · [Verification log](Verification/Replay.txt) · [Exact examples](Examples/pentagons.tsv)

For every positive odd integer $m$, five distinct points of $\mathbb Q^3$ can be placed in a symmetric cycle with all five edge lengths equal to $\sqrt{2m}$. The construction uses two primes in arithmetic progressions and rational conics.

This gives a proof of **Conjecture 2** of [Brouwer, Joe and Noble, *Odd vector cycles in ℤᵐ*, p. 14](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=14). It also answers [Questions 2 and 3 of Joe and Noble](https://arxiv.org/pdf/2303.09513#page=10). The odd-girth classification answers [Bau, Johnson and Noble, Question 3](https://par.nsf.gov/servlets/purl/10249952#page=11) for every positive real distance. We make no priority or peer-review claim.

## Compare the questions with the proof

The [second external Lean receipt](https://isitsolved.com/lean/receipts/1ed4a6ede20f) reports **ACCEPTED** for [ten statements at 3b8799484e](https://github.com/JonRad2001/rational-pentagons/tree/3b8799484ed0f6f03ed3426b405b6e07aefb8698). It covers all four question formulations below, the Euclidean interpretation, the case of irrational squared distance, the reflection formula and construction, and the two checks for $22$.

The [side-by-side guide](Verification/Questions/README.md) pairs each source page with a Lean theorem and its [full statement](Verification/Questions/Receipt.txt). The statements use rational coordinates, ordinary Euclidean distance and Mathlib's definition of a cycle. The first two results concern the length of the shortest odd cycle. All four answers draw on the same pentagon construction.

* The [answer to Bau, Johnson and Noble](SourceQuestions.lean#L57) is that every positive real distance gives a graph with a triangle, a graph with minimum odd cycle length five, or a graph with no odd cycle. If $d^2$ is irrational there is [no edge at all](SourceQuestions.lean#L26).
* [Brouwer, Joe and Noble](SourceQuestions.lean#L85) predict a minimum of five throughout their set $T$. Their condition allows $198=3^2\cdot 22$.
* Joe and Noble ask for [a five-cycle](SourceQuestions.lean#L138) and [one satisfying their symmetry condition](SourceQuestions.lean#L119). In the latter, $P_2$ and the midpoint of $P_1,P_3$ are both equidistant from $P_0,P_4$. They restrict $T$ to squarefree inputs. The construction also gives [a reflection of the whole pentagon](SourceQuestions.lean#L186) in the perpendicular bisector plane, a stronger requirement.

## Citation and external verification

The [first external Lean receipt](https://isitsolved.com/lean/receipts/3cc8358d19e1) reports **ACCEPTED** for the [released commit](https://github.com/JonRad2001/rational-pentagons/tree/8f41c635137b7f8339780b5175a85ea4de44fc74). Its six named theorems cover the symmetric construction, the conjectured odd girth and the classification of induced lengths in both the graph and metric formulations. The journal [preprint](https://isitsolved.com/journal/2612.02140/symmetric-pentagons-and-induced-cycles-in-rational-three) and the [versioned release](https://github.com/JonRad2001/rational-pentagons/releases/tag/proof-20261231-8f41c63513) give citation and reproduction details. The check concerns the Lean statements. Their correspondence with the questions in the literature is open to human review.

The [coplanar case](https://isitsolved.com/journal/2612.02141/odd-coplanar-vector-cycles-in-three-dimensions) imposes an additional plane condition on the steps. The [lattice paper](https://isitsolved.com/journal/2612.02143/five-diagonals-and-the-symmetries-of-lattice-pentagons) tests the five diagonals when all vertices must be integral. The [denominator paper](https://isitsolved.com/journal/2612.02144/the-least-denominator-of-a-rational-mirror-pentagon) bounds the cost of imposing a reflection in rational space. The two receipts for this repository have separate scopes from these follow-up works.

## Compare three choices of symmetry

[Save the offline comparison](https://raw.githubusercontent.com/JonRad2001/rational-pentagons/main/Examples/Grid.html) as **Grid.html** and open it in a browser. Select $190$ and the third question to see the reflected copy of each pentagon. All three have the same side length. The middle one meets the two conditions of Joe and Noble, yet its reflected point $P_1$ misses $P_3$ by about $16.38$ units. The middle pentagon has a half-turn symmetry. The one on the right has a plane of reflection. Try $358$ and $1978$ for the other two cases where the least denominators differ.

**A strict gap at 358.** For squared side $358$, the midpoint condition of Joe and Noble can first be met on a grid of thirds. Reflection requires a grid eleven times as fine, with spacing $1/33$. [Four local Lean results](Verification/Grid358/README.md) prove both minima over all placements and check the two examples. The example on thirds fails the reflection test for all ten cyclic labelings. To see the gap yourself, select $358$ in the comparison above and turn on the reflected copy.

## Try the five points

For squared length $22$, a grid of thirds already permits a plane of reflection. Divide each entry below by **3**.

```text
(0,0,0)   (-14,1,1)   (-9,3,14)   (-4,16,16)   (6,9,9)
```

The first edge has squared length $(14^2+1^2+1^2)/9=22$. [Download the interactive example](https://raw.githubusercontent.com/JonRad2001/rational-pentagons/main/Examples/Pentagons.html) and open the saved HTML file in a browser to check all ten distances, rotate the points and inspect the reflection. The page runs offline in German and English.

**Why thirds?** [Brouwer, Joe and Noble, Theorem 4](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=8) rule out an integral pentagon at $22$. A step on a half-unit grid would also be integral, since three integer squares summing to $88$ must all be even. [On page 14](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=14) the authors observe that thirds suffice for an unrestricted cycle at all 16 exceptional values. The coordinates above realize the reflection as well.

The [finite checks](Examples/denominators.md) give the least denominators for those 16 values under three conditions. At squared length $190$ the minimum is 3 with no symmetry requirement, 11 under the midpoint condition of Joe and Noble and 85 for a plane of reflection. [All 33 coordinate lists](Examples/denominators.tsv) can be checked with `python3 Examples/denominators.py`. This supplementary calculation is separate from the Lean receipts. For $22$ Lean also verifies [the coordinates and reflection](SourceQuestions.lean#L228) and [the lower bound on the denominator](SourceQuestions.lean#L334).

## What the proof says

Call the graph on rational triples with edges at distance $\sqrt t$ the distance graph of $t$. An induced cycle has distinct vertices and edges exactly between cyclic neighbors. Its length is the number of vertices. The **odd girth** is the smallest odd cycle length, with infinity allowed.

For any positive rational squared distance $t$, write $t=a^2s$ with $a$ a positive rational and $s$ a squarefree positive integer. Call an odd prime bad here if it is $2$ modulo $3$.

| Squarefree part $s$ | Odd girth | All possible induced cycle lengths |
| --- | --- | --- |
| $7$ modulo $8$ | ∞ | None. The graph has no edges. |
| Other odd $s$ | ∞ | Even integers from 4 on |
| Even $s$ divisible by a bad prime | 5 | All integers from 4 on |
| Other even $s$ | 3 | All integers from 3 on |

In the original preprint the following integer triples divided by **33** give a symmetric induced pentagon at distance $\sqrt{22}$.

```text
(0,0,0)   (143,-22,-55)   (165,121,-110)   (199,62,29)   (66,99,99)
```

The integral problem at the original distance is different. Clearing denominators scales every edge. This work does not settle the integer-lattice conjecture in the same paper, or determine the chromatic number in the triangle-free case.

## Finding the exact statements

All six primary theorems are in the namespace `RationalPentagons`.

| Declaration | Scope |
| --- | --- |
| [`symmetric_twice_odd`](RationalPentagonTheorem.lean) | An injective symmetric five-cycle for every $2m$ with $m$ odd |
| [`brouwer_joe_noble`](RationalPentagonTheorem.lean) | Odd girth exactly 5 throughout the authors' set T, including nonsquarefree inputs |
| [`rational_odd_girth`](RationalPentagonTheorem.lean) | The middle column for every positive rational $t$ |
| [`rational_induced_lengths`](RationalPentagonTheorem.lean) | The last column for every positive rational $t$ |
| [`metric_pentagon`](EuclideanSpectrum.lean) | The squarefree-part predicate, triangle obstruction and both symmetry equations in the ordinary Euclidean metric |
| [`metric_spectrum`](EuclideanSpectrum.lean) | An equivalence with a direct coordinate statement using Euclidean distance and cyclic indices |

The two-prime proof runs from [RationalFrames](RationalFrames.lean) through [PrimitiveConic](PrimitiveConic.lean), [ConicResidues](ConicResidues.lean), [DiagonalCoefficients](DiagonalCoefficients.lean), [TwoConics](TwoConics.lean) and [ReflectedNorms](ReflectedNorms.lean). It allows repeated prime factors in the moduli. Sorting the projection coefficients proves injectivity even if the first coefficient is negative.

The other steps are the [triangle obstruction](TriangleObstruction.lean), [remaining distance classes](RemainingCases.lean), [scaling and classification](RationalClassification.lean) and [induced Cartesian products, cubes and cycles](InducedCycles.lean). The alternative route in [PrimePatterns](PrimePatterns.lean) takes a theorem on four simultaneous prime values as an explicit premise. Neither that module nor [FourForms](FourForms.lean) is imported by the main result.

## Reproduce the checks

Install Elan, Git and Python 3.10 or later. Use an ordinary checkout of this repository with the pinned manifest. Mathlib uses substantial disk space. The cache command avoids building Mathlib from source.

```sh
lake exe cache get
lake build
lake env python3 Verification/verify.py
lake env lean Verification/Statements.lean
lake env python3 Verification/Questions/verify.py
lake env python3 Verification/Grid358/verify.py
python3 Examples/denominators.py
python3 Examples/pentagons.py
python3 Examples/quartics.py
```

On Windows use `python` if that is the Python executable. [The verification script](Verification/verify.py) needs only the Python standard library. It compiles each of the original 21 modules again, replays proof terms with `leanchecker` and audits 528 explicitly named declarations, including 460 theorems and lemmas. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The output contains each Lean file's SHA-256 digest. Generated auxiliaries are outside the source census. Kernel replay is local and uses Lean's own checker.

The [supplementary verifier](Verification/Questions/verify.py) separately recompiles and replays the 22nd module. It checks which libraries supply the definitions in each of the ten public theorem statements and audits their axioms.

The [optional check at 358](Verification/Grid358/verify.py) separately builds [Grid358.lean](Grid358.lean) against EuclideanSpectrum, replays its proof terms and prints the [four theorem statements and their axiom dependencies](Verification/Grid358/Receipt.txt). The check is local. The two external receipts and the [earlier verification release](https://github.com/JonRad2001/rational-pentagons/releases/tag/verification-20261231) predate this supplement.

The preprint can be rebuilt with `python3 Paper/build.py` using pdfLaTeX with the listed packages, ReportLab and pypdf. It includes a worked rational example, a short proof of the conic criterion and a map from the argument to the Lean files.

## Attribution and scope

[Jonathan Radeck](https://github.com/JonRad2001) initiated and owns this research project. GPT-6.3 Astra and Claude Opus 5.6 carried out the mathematical development, Lean implementation and cross-checks. [Contributions](CONTRIBUTIONS.md) distinguishes the roles. The [research log](Research-log.md) includes the earlier conditional approaches. The [background note](Background.md) covers the related unit-distance problem over number fields, the limits of those results and the corrected tests. See [source records](Sources.md) for prior results and document hashes.

Code and accompanying material in this repository are provided under [Apache-2.0](LICENSE). Third-party works and dependencies retain their own licenses.
