# Research record

All times are UTC on 31 December 2026. A check time records local evidence. No claim about priority, journal review or certification by an outside body follows from these entries.

## Number fields

* 06:05:43. Claude Opus 5.6 recorded the Lean checks for the two-colour criterion in dimension three. The criterion agrees with a specialization of Reid's work. The original source has been retained.
* 06:10:30 to 06:11:18. GPT-6.3 Astra reproduced the compilation and kernel replay and queried 66 declarations. A later census also includes the inductive predicate `EvenSum`.
* 06:32:25. Opus began the separate short-cycle problem. The earlier criterion alone does not bound the first odd cycle.
* 06:43:02. Opus checked the triangle criterion, the construction from a representation of 23, and the Legendre congruence lemma.
* 06:51:55. Verification of the quadratic-field classification.
* 06:57:20 to 06:58:18. Verification of the odd-index and Galois results.
* 06:59:15. A local directory shadowed the Lean module. Renaming that working directory fixed the combined build.
* 07:01:47. Opus completed its combined Lean and kernel replay.
* 07:04:06 to 07:05:05. Astra reproduced the build, replay and the axiom audit on the 119 named declarations in `ShortCycles`.

## Rational distances

* 07:21:53. A separate GPT-6.3 Astra review produced a proposed rational construction for Conjecture 2 of Brouwer, Joe and Noble. Its ingredients were four simultaneous prime values, quadratic reciprocity and an argument with local norms. Scaling the previous number-field result alone would be insufficient. For example, at squared distance 30 the rational graph is triangle-free, while over ℚ(√30) the unit graph has triangles.
* 07:33. The directing Astra session found a translation argument for extending induced cycles. The two translated endpoints must be non-adjacent. The rotation and projection choices for the initial pentagon matter.
* 07:34. New arithmetic simplification in the directing session. Choose a common auxiliary prime q congruent to −1 modulo 2m and to 1 modulo 4 with (2m/q) = 1. Two applications of the elementary congruence criterion replace the local quadratic form classification. Choose q larger than both products of prime values. For H equal to either product use X² + 2m Y² = qH over ℚ. For the common axis use qR² + S² = 2m.
* 07:35:21. The Opus review found no gap in the original prime-value proof, and drew attention to Question 3 of Joe and Noble. It separately proposed a proof using a reflection and local approximation instead of prime patterns. That alternative needs a separate audit and is not required for the prime-value proof.
* 07:36:09. Checked the exact symmetry definition in Joe and Noble. Use four steps in the order x, y, y, x along the axis, opposite transverse components in each equal pair, then return by the negative axis. A positive projection x strictly between 0 and 1/2 makes the vertices distinct.
* 07:40:13. Lean checked the binary norm criterion using the earlier Legendre proof.
* 07:42:25. Lean checked existence of the auxiliary prime and common orthogonal frame data, using Dirichlet's theorem in Mathlib.
* 07:43:35. Lean checked both orthogonality and the squared lengths of the transverse vectors.
* 07:44:44. Lean checked simultaneous realization of the two projections assuming elementary splitting and congruence conditions.
* 07:45:16. Separate compilation of `ProjectionConics.lean` succeeded.
* 07:46:08. A separate Lake build followed by re-elaboration, kernel replay and an axiom audit verified all 186 named declarations of the first two modules, including 169 theorems and lemmas.
* 07:48:47. The combined residue case split was too large for the elaborator. Reducing one linear form at a time gives a checked proof of the complete reciprocity table.
* 07:49:55. Lean checked simultaneous splitting from the prescribed prime pattern.
* 07:51:47. Verified both projection parameters, their sum and positivity assuming one instance of the pattern.
* 07:52:11. Separate compilation of `FourForms.lean` succeeded.
* 07:57:19. Lean finished the reduction to `FourPrimeForms`, including all local obstructions, the cone and all pairwise determinants. The classical theorem is an explicit hypothesis, outside this Lean verification.
* 07:57:40. Separate compilation of `PrimePatterns.lean` succeeded.
* 08:03:11. Checked the symmetric configuration for every twice-odd squared length assuming that external theorem. The strict increase of five axial coordinates supplies injectivity.
* 08:03:47. Separate compilation of `SymmetricPentagons.lean` succeeded.
* 08:06:26. The triangle-to-norm argument was formalized using a rational normal of squared length three and a reflection to the plane perpendicular to (1,1,1).
* 08:09:13. Lean checked unconditionally that the stated set T excludes triangles, and conditionally that the odd girth is five. The proof uses the elementary fact that cubing is injective modulo primes congruent to two modulo three.
* 08:09:57. Separate compilation of `TriangleObstruction.lean` succeeded.
* 08:10:49. An independent exact search found short rational witnesses for every element of T₁ in Theorem 3. It tested both symmetry conditions, distinctness and the adjacency of every pair of vertices.
* 08:13:13. Lean checked the aggregate theorem `all_exceptional` for exactly the sixteen listed integers. It has no prime-pattern hypothesis.
* 08:15:40. All eight Lean modules built with Lake.
* 08:19:27. The separate text scan halted on a comment about the prime-pattern premise. The comment was reworded, the scanner was retained and the entire run was restarted.
* 08:29:14. All eight modules passed a fresh Lean and leanchecker run. The audit enumerated 288 declarations, including 250 theorems and lemmas. The general construction still explicitly assumes `FourPrimeForms` in Lean. The list of sixteen cases is unconditional.
* 08:35:57. Claude Opus 5.6 completed its separate kernel check of the induced-cycle extension. The proof generalizes translation of a path to finite Cartesian products by avoiding finitely many bad reflections. The classification of induced lengths applies to realized distances in dimension at least three over any ordered field.
* 08:38:11. The two induced-cycle modules were transferred without modification. Their SHA-256 values begin c3ff4b1d and e745664c.
* 08:39:23. Astra connected the sixteen unconditional results with the induced-cycle theorem. A second formulation states the property directly in rational coordinates.
* 08:40:15. The scaling isomorphism extends the result to all nonzero rational square multiples of the sixteen integers.
* 08:40:48. Separate Lean compilation of `ExceptionalSpectrum.lean` succeeded.
* 08:42 to 08:45. Astra derived a different proof from a specialization of the reflection suggested by Opus. A congruence choice diagonalizes the remaining system into two conic equations for a second prime. The original draft has been preserved.
* 08:46 to 08:49. An independent Astra review confirmed the identities and local conditions and provided two further simplifications. The first prime gives the orthogonal frame directly. Ordering the two projections removes a positivity assumption.
* 08:51:41. The first prime and the orthogonal frame were checked in the Lean editor.
* 08:52:13. Separate compilation of `RationalFrames.lean` succeeded.
* 08:58:11. Opus completed separate checks of the odd and triangle cases, and of a full rational classification taking the remaining odd-girth-five statement as an input.
* 08:59:36. The editor accepted the primitive conic and the choice of direction. An idempotent power selects a sign at every odd prime power at once.
* 09:00:20. The two classification files were transferred with identical hashes. The separate Lean compilation of `PrimitiveConic.lean` succeeded.
* 09:03:38. The first conic now comes with the required congruences after division by common factors.
* 09:04:34. The coefficient unit conditions checked successfully.
* 09:04:54. Separate Lean compilation of `ConicResidues.lean` succeeded. The next combined build will include the induced-cycle and rational-classification modules.
* 09:09:19. The local conditions on D and c were checked. The identity modulo E and the split residue modulo p give a square unit modulo the composite c, with no squarefreeness restriction.
* 09:09:43. `DiagonalCoefficients.lean` compiled independently.
* 09:12:55. A single prime in the prescribed progression yields both remaining conics. The proof uses no simultaneous prime premise.
* 09:13:19. `TwoConics.lean` compiled independently.
* 09:16:49. The diagonalization now supplies both deficits as norm values.
* 09:17:07. Ordered projections were checked unconditionally in the editor.
* 09:18:44. The separate compilation of `ReflectedNorms.lean` finished. An editor import attempted before compilation finished was retried after the object became available.
* 09:20:04. The first unconditional Lean check of `symmetric_twice_odd` and `brouwer_joe_noble` succeeded. The latter is the odd-girth claim on every integer in the source set T.
* 09:20:33. The unconditional odd girth and induced-cycle classification for positive rational squared distance checked. The editor reported only propext, Classical.choice and Quot.sound for the four main statements.
* 09:20:56. A separate Lean process compiled `RationalPentagonTheorem.lean` successfully.
* 09:23:20. The equivalence of the source squarefree-part definition with the valuation criterion was proved for any squarefree decomposition.
* 09:23:39. A version using the real Euclidean metric on rational points, with the unequal positions and both symmetry conditions, checked successfully.
* 09:24:10. The entire induced spectrum checked with the real metric. At 09:24:29 the editor displayed the three allowed axioms for each new principal result.
* 09:24:33. A separate Lean process accepted `EuclideanSpectrum.lean`.
* 09:25:43. All sixteen modules through `ConicResidues` passed the combined source, kernel and dependency checks. The new five modules are now included in the next run.
* 09:28:42. Lake completed its 21-module build and a fresh source, kernel and dependency check began.
* 09:37:17. A separate Claude Opus 5.6 review reported agreement with the source questions, including the squarefree-part predicate. It also checked the arithmetic on examples. The earlier working draft used one extra prime and a distinctness argument limited to the triangle-free case. The manuscript follows the final two-prime proof and orders the projections instead. The increasing heights mentioned in the earlier log apply to the first construction only.
* 09:45:02. The ten-page manuscript was built. All pages were rendered for visual inspection.
* 09:46:10. All 21 modules on source commit 9dae1b13342341cd08b96cc9dfe6b7c5def107c6 passed re-elaboration and kernel replay. The declared dependencies were checked for 528 named declarations, including 460 theorems and lemmas. Each of the six main statements uses only propext, Classical.choice and Quot.sound. This is a local check.
* 09:47:44. The four-prime alternative was moved outside the import graph of the main result. The shared Jacobi lemma now belongs to ProjectionConics. The three conditional corollaries live in PrimePatterns.
* 09:50 to 09:51. Lake built the reorganized modules. A separate GPT-6.3 Astra manuscript review found no mathematical gap and checked all sixteen tabulated examples. It pointed out a wording issue about integral points on the conic and the need to define the lattice notation.
* 09:51:52. The manuscript now defines the lattice quantity. A comment in PrimitiveConic was clarified to say that the integral point is on the homogeneous conic. The proof text is unchanged.
* 09:52:45. Exact Hensel inputs and the fourth quartic example verified. The rational witness search reproduced all sixteen entries of the TSV file.
* 09:53:25. The final manuscript built twice with identical SHA-256. The updated example page was inspected.
* 09:55:30. The short statement comparison in Verification/Statements.lean ran successfully, including all six axiom queries.
* 10:08:18. All 21 reorganized modules passed the full sequence of source compilation, kernel replay and dependency checks. The hashes in Verification/Replay.txt are for the reorganized sources. The two optional modules were checked last, after the complete metric theorem.

## Checking the statements and examples

* 15:25. The [first external Lean receipt](https://isitsolved.com/lean/receipts/3cc8358d19e1) accepted six named statements from the released sources.
* 21:47. The [integer checks](Examples/denominators.md) matched the separate enumeration of rational grid points for 48 minima. The 33 witnesses cover all 16 values. This calculation is separate from the formal proof.
* 21:51. Verified the publisher and NSF copies of Bau, Johnson and Noble, p. 23, and the source pages linked in the [comparison guide](Verification/Questions/README.md). The two definitions of T give different domains.
* 21:55. A second build in the publication checkout completed. A separate set of tests rejected 171 altered tables, including three false claims that the weaker symmetry witness also has the specified reflection and three attempts to replace the least midpoint denominator by the larger mirror denominator.
* 21:56. A clean compilation of SourceQuestions and kernel replay reproduced the [local log](Verification/Questions/Receipt.txt), including the ten public statement types and axiom checks.
* 22:00:59. The [second external Lean receipt](https://isitsolved.com/lean/receipts/1ed4a6ede20f) accepted all ten named statements at [3b8799484e](https://github.com/JonRad2001/rational-pentagons/tree/3b8799484ed0f6f03ed3426b405b6e07aefb8698). The checker reported no missing statement, unapproved axiom, native proof or build error.
* 22:16. The [verification release](https://github.com/JonRad2001/rational-pentagons/releases/tag/verification-20261231) archived the comparison of the source questions, both interactive examples and the grid table.
* 22:47. A fresh local build and kernel replay of [Grid358](Verification/Grid358/README.md) reproduced the four theorem statements and their dependencies. These include the least denominator 3 for the two bisector conditions and 33 for reflection at squared side 358.
* 22:48. An integer calculation reproduced the counts of 119,794 pairs and 30,732 bounded tests. For odd denominators up to 33, the only mirror parameters that pass the square test with the smaller height first are $(D,a,b,|q|,|z|)=(33,-22,55,2112,44)$. The second row at 358 in the [coordinate table](Examples/denominators.tsv) realizes these parameters.
