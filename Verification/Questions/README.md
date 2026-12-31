# Four source questions in Lean

[SourceQuestions.lean](../../SourceQuestions.lean) gives each question its own theorem in the namespace `SourceQuestions`. The [local receipt](Receipt.txt) prints the full types, including the vertex and walk types, before the axiom lists.

[External Lean check](https://isitsolved.com/lean/receipts/1ed4a6ede20f) · **ACCEPTED** for all ten statements at [commit 3b8799484e](https://github.com/JonRad2001/rational-pentagons/tree/3b8799484ed0f6f03ed3426b405b6e07aefb8698). The service checked formal derivations. Comparing the meanings of the statements with the papers is a separate task for readers.

## What to compare

| Published question | Lean statement | Scope |
| --- | --- | --- |
| Sheng Bau, Peter Johnson and Matt Noble, [Question 3, p. 23](https://par.nsf.gov/servlets/purl/10249952#page=11) | [`bau_johnson_noble_q3`](../../SourceQuestions.lean#L57) | For every real $d>0$, the least odd cycle length is 3 or 5, or the set of odd cycle lengths is empty and the graph is bipartite. |
| Gaston A. Brouwer, Jonathan Joe and Matt Noble, [Conjecture 2, p. 14](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=14) | [`brouwer_joe_noble_c2`](../../SourceQuestions.lean#L85) | For every $t$ in their [set $T$, p. 2](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=2), the least odd cycle length at distance $\sqrt t$ is 5. |
| Jonathan Joe and Matt Noble, [Question 2, p. 6](https://arxiv.org/pdf/2303.09513v1#page=6) | [`joe_noble_q2`](../../SourceQuestions.lean#L138) | Five distinct rational triples have all five cyclic distances equal to $\sqrt t$. This gives a copy of $C_5$ as a subgraph. |
| Joe and Noble, [Question 3 and Step 1, p. 10](https://arxiv.org/pdf/2303.09513v1#page=10) | [`joe_noble_q3`](../../SourceQuestions.lean#L119) | Both $P_2$ and the real midpoint of $P_1,P_3$ are equidistant from $P_0,P_4$. The same pentagon has no chords. |

The first reference is [*On Single-Distance Graphs on the Rational Points in Euclidean Spaces*](https://doi.org/10.4153/S0008439520000181), Canadian Mathematical Bulletin 64 (2021), 13–24. The second is [*Odd Vector Cycles in ℤᵐ*](https://doi.org/10.5281/zenodo.11352659), Integers 24A (2024), A5. The last two use [*A Triangle-free, 4-chromatic ℚ³ Euclidean Distance Graph Scavenger Hunt!*](https://arxiv.org/abs/2303.09513v1), arXiv:2303.09513v1 (2023).

**The two sets called $T$ differ.** In the 2024 paper, $t\equiv 2\pmod 4$ and $t=a^2s$ with $s$ squarefree. At least one odd prime divisor $p$ of $s$ must satisfy $p\equiv 2\pmod 3$. For example, $198=3^2\cdot22$ qualifies with $p=11$. [Joe and Noble, p. 2](https://arxiv.org/pdf/2303.09513v1#page=2) require $t$ itself to be even and squarefree, with such a prime divisor of $t$. Thus 22 qualifies and 198 does not. In Lean, `Squarefree t` excludes zero. The proof derives $t\equiv2\pmod4$ from evenness and squarefreeness.

**Metric and minimum.** The coordinate inclusion $\iota$ sends a rational triple into `EuclideanSpace ℝ (Fin 3)`. [`metric_adj`](../../SourceQuestions.lean#L18) proves that adjacency means Euclidean distance $d$. A closed Mathlib walk counts only when `w.IsCycle` and `Odd w.length` hold. `IsLeast L k` asserts both attainment and minimality among all such cycles. When $d^2$ is rational, the proof uses `rational_odd_girth` at $t=d^2$. Otherwise [`no_edge_of_irrational_sq`](../../SourceQuestions.lean#L26) rules out every edge, since a sum of three rational squares is rational.

## Two additional checks

**Plane reflection.** The two equalities in Question 3 are the authors' symmetry test. We prove a stronger property separately. [`reflection_formula`](../../SourceQuestions.lean#L152) identifies Mathlib's reflection in the perpendicular bisector of $0,e$ with $w\mapsto w+((t-2w\cdot e)/t)e$ on rational triples, where $t=e\cdot e>0$. For every odd natural $m$, [`reflection_twice_odd`](../../SourceQuestions.lean#L186) gives an injective pentagon of squared side $2m$ with $P_0=0$ and $e=P_4$. This reflection sends $P_i$ to $P_{4-i}$.

**Denominator 3 at $t=22$.** [`example_22`](../../SourceQuestions.lean#L228) checks the following numerators divided by 3, including the reflection and all chord tests.

```text
(0,0,0)   (-14,1,1)   (-9,3,14)   (-4,16,16)   (6,9,9)
```

[`least_denominator_22`](../../SourceQuestions.lean#L334) minimizes the positive grid denominator $D$ even for closed five-step walks with repeated vertices. Clearing the denominator makes the squared step length $22D^2$. For $D=1,2$ each coordinate step divided by $D$ belongs to $\{\pm2,\pm3\}$. Five such values summing to zero have sum of squares 30. The three coordinates would contribute $90D^2$, yet the five steps require $110D^2$. Lean checks the finite cases in its kernel. For context, Brouwer, Joe and Noble prove $C_3(22)=9$ using the coordinate restrictions in [Theorem 4, pp. 8–9](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=8) and report $C_3(9t)=5$ throughout $T_1$, including 22, on [p. 14](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=14).

## Reproduce the local check

From the package root with the pinned dependencies and Mathlib cache in place, run

```sh
lake build SourceQuestions
lake env python3 Verification/Questions/verify.py
```

Use `python` on Windows if needed. [verify.py](verify.py) uses the Python standard library. It recompiles only this module into a temporary directory, puts that directory first on the Lean search path, runs `leanchecker -v SourceQuestions` and invokes [Check.lean](Check.lean). To inspect a built module directly, run `lake env lean -j1 Verification/Questions/Check.lean`.

The checker examines the constants in each elaborated type, including implicit arguments. It allows modules under `Init`, `Lean`, `Std`, `Mathlib` and the rational cast in `Batteries.Classes.RatCast`. Proof bodies reuse the project. Each of the ten named theorems passed the axiom check with only `propext`, `Classical.choice` and `Quot.sound`.

The [local run](Receipt.txt) used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with the existing compiled imports corresponding to the [base sources](https://github.com/JonRad2001/rational-pentagons/tree/8f41c635137b7f8339780b5175a85ea4de44fc74). The receipt records SHA-256 hashes of the two Lean inputs. The [original audit](../Replay.txt) covers the earlier 21 modules. The [first receipt](https://isitsolved.com/lean/receipts/3cc8358d19e1) covers six theorems from that revision.
