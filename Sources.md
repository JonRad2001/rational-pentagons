# Source map

These are references to the original authors' material. Dates in the research log record local progress only. The original source documents are not distributed with this repository.

## Rational distance graphs

* S. Bau, P. Johnson and M. Noble, [On Single-Distance Graphs on the Rational Points in Euclidean Spaces](https://doi.org/10.4153/S0008439520000181), *Canadian Mathematical Bulletin* 64 (2021), 13–24. [Question 3, p. 23](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2DE2703398C1D4C409326EA97858360A/S0008439520000181a.pdf/on_singledistance_graphs_on_the_rational_points_in_euclidean_spaces.pdf#page=11) asks about every real distance $d>0$. The [formal comparison](Verification/Questions/README.md) includes the case where $d^2$ is irrational.
* G. A. Brouwer, J. Joe and M. Noble, [Odd vector cycles in ℤᵐ](https://doi.org/10.5281/zenodo.11352659), *Integers* 24A (2024), A5. The journal PDF defines T on p. 2 and gives Conjecture 2 on p. 14. T contains integers congruent to 2 modulo 4 whose squarefree part contains an odd prime congruent to 2 modulo 3. In particular T does not require the integer itself to be squarefree. Theorem 3 and p. 14 discuss the sixteen exceptions below one million for the integral search and their rescalings. The list in `ExceptionalCases.lean` comes from there.
* J. Joe and M. Noble, [A Triangle-free, 4-chromatic ℚ³ Euclidean Distance Graph Scavenger Hunt!](https://arxiv.org/abs/2303.09513v1), arXiv v1, Questions 2 and 3, pp. 6 and 10. Their T is the squarefree subfamily. Question 3 asks for the two perpendicular-bisector conditions formalized by `SymmetricFive`. This is a question about a cycle in three-space. It does not impose coplanarity.
* M. Noble, [Isosceles triangles in ℚ³](https://math.colgate.edu/~integers/s9/s9.pdf), *Integers* 18 (2018), A9, Theorem 6. The triangle criterion is part of the mathematical background. The proofs in `TriangleObstruction.lean` and `RemainingCases.lean` give both directions at twice-odd squared lengths. References to the earlier coloring results of P. D. Johnson Jr. and T. Chow follow the introduction of Joe and Noble.
* B. Horvat and T. Pisanski, [Products of unit distance graphs](https://doi.org/10.1016/j.disc.2009.11.035), *Discrete Mathematics* 310 (2010), 1783–1792. Related product result. Here the reflection argument preserves the exact induced adjacency relation over ordered fields.

## Number fields and alternative methods

* M. Reid, [On the connectivity of unit distance graphs](https://doi.org/10.1007/BF01858462), *Graphs and Combinatorics* 12 (1996), 295–303. See Propositions 3.7 and 3.9 and Theorem 3.10 in the archived author version. See also [Background.md](Background.md).
* M. K. Darkey-Mensah and B. Rothkegel, [Computing the length of sum of squares and Pythagoras element in a global field](https://doi.org/10.3233/FI-2021-2100), Proposition 3 and Theorem 8. P. Koprowski and A. Czogała, [Computing with quadratic forms over number fields](https://arxiv.org/abs/1304.0708). These are relevant to the arithmetic premises in the separate general number-field theorem.
* Y. Harpaz, A. N. Skorobogatov and O. Wittenberg, [The Hardy–Littlewood conjecture and rational points](https://arxiv.org/abs/1304.3333), Theorem 1.1. B. Green and T. Tao, [Linear equations in primes](https://arxiv.org/abs/math/0606088). The sufficient simultaneous prime statement is explicit in the optional module `PrimePatterns`. The two-prime proof uses Dirichlet's theorem from Mathlib and does not rely on that alternative.

## Document fingerprints

SHA-256 of the referenced copies, retrieved on 31 December 2026 UTC. Preprint servers can replace unversioned documents. These hashes identify the copies consulted.

| Document | UTC | SHA-256 |
| --- | --- | --- |
| [Bau, Johnson and Noble, publisher](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2DE2703398C1D4C409326EA97858360A/S0008439520000181a.pdf/on_singledistance_graphs_on_the_rational_points_in_euclidean_spaces.pdf) | 21:51 | `d112a182d7465cbcd318ff6b7882adddfca595f1acb8d0dc34646f311c99da4a` |
| [Bau, Johnson and Noble, NSF copy](https://par.nsf.gov/servlets/purl/10249952) | 21:51 | `520db1aecd4f50f521ec82068590ce8ccc1a209fc106b87ab635d405d3ffdb82` |
| [Brouwer, Joe and Noble](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf) | 07:30:45 | `42cf53f1348febf3c8fb2cc4827af4c28806a9baa994617b6f10da221d7f406c` |
| [Harpaz, Skorobogatov and Wittenberg](https://arxiv.org/pdf/1304.3333) | 07:30:44 | `e09d457c0620ba896ca60793f5ea67af5b109734e19d01d969d474424ff86177` |
| [Green and Tao](https://arxiv.org/pdf/math/0606088) | 07:30:45 | `4cc772cfa6f2f9fa2af82d07b6323669c8150ac1911e83a245cc667f956500f5` |
| [Noble](https://math.colgate.edu/~integers/s9/s9.pdf) | 07:30:45 | `20b8c33ce4acb384e7f334ef06131d1bd061cda473246a868ac75d8cfbb9cf6e` |
| [Joe and Noble](https://arxiv.org/pdf/2303.09513v1) | 07:30:46 | `e711d1211f53dcdd07e3742ae844df4f3fd81094fc7d4ccb1ad714834d4a3255` |
| [Darkey-Mensah and Rothkegel](https://arxiv.org/pdf/2102.08741) | 07:30:46 | `c11c371d0830f055cf994ecb54a6cc7ca134cb0da501c180260b6ec99254e3e9` |
| [Koprowski and Czogała](https://arxiv.org/pdf/1304.0708) | 07:30:46 | `3ad31a76d1a82b2073fa49040ef2d6b4c9ec8b074b1f22bc0a44f2ed3ff56def` |
| [Reid](https://web.archive.org/web/20100531144045id_/http://www.math.ucf.edu/~reid/Research/Connectivity/connectivity.pdf) | 07:30:47 | `84c48e8bc650398525cad002f79a72cabf48c8e76225f8fda1eb263d6c427b68` |

The released Lean sources use [Lean 4.33.1](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). [lake-manifest.json](lake-manifest.json) records the transitive package revisions.
