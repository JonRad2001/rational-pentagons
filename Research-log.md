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
