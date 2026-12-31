# Contributions

**Jonathan Radeck** ([JonRad2001](https://github.com/JonRad2001)) initiated and owns the research project. He requested a substantive contribution to a difficult mathematical question, the use of Lean and independent checks, and preservation of the results. He authorized publication on GitHub. He did not claim to have personally derived or verified each step. Git authorship records the account under which this work was prepared.

## Mathematical development and verification

* **Claude Opus 5.6** developed the number-field coloring and short-cycle formalizations, including the pigeonhole proof of the conic criterion. It examined the earlier argument via prime patterns and identified the extra symmetry condition. An early reflection idea suggested treating a pair of binary norms together. Follow-up work supplied the induced-cycle results, the remaining distance classes, the square-class normalization and a classification conditional on the pentagon theorem. The final theorem supplies this input.
* **GPT-6.3 Astra** produced the initial approach via four prime values in a separate review. The main research session developed the two-prime proof with its explicit residue conditions, diagonalization, simultaneous norm representations and geometric assembly. Further GPT review simplified the frame and ordering. The main session implemented the rational arithmetic and pentagon formalization, triangle obstruction, Euclidean restatement, exact examples, package, preprint and verification scripts.
* Separate AI checks compared the Lean types with the original questions, verified exact examples and read the mathematical argument. A review of the early side experiment detected incorrect quartic classifications. The project keeps the corrected exact checks in [Background.md](Background.md).

## Additional examples

Jonathan Radeck directed the review. GPT-6.3 Astra found the reflected example on the grid of thirds and checked minimal denominators by integer point enumeration. A second Astra calculation used necessary arithmetic tests and explicit witnesses to reproduce all 48 minima. Claude Opus 5.6 implemented the two interactive examples. GPT-6.3 Astra independently checked the exact equations and all five choices of the distinguished edge for each grid witness. The grid of thirds for unrestricted pentagons and the integral obstruction at 22 are credited to Brouwer, Joe and Noble in [the numerical supplement](Examples/denominators.md).

## Source comparison

GPT-6.3 Astra formalized the four questions, the plane reflection, the example at 22 and its lower bound. The public theorem types use standard library definitions to make the comparison with the papers explicit. This supplement builds on the original construction. It also draws on the integral obstruction of Brouwer, Joe and Noble in their Theorem 4.

## The grid at 358

GPT-6.3 Astra formalized the two lower bounds and explicit witnesses in [Grid358.lean](Grid358.lean). A second calculation enumerated the two Gram determinants and the possible heights. A fresh local compilation, kernel replay and axiom check reproduced [the exact log](Verification/Grid358/Receipt.txt).

## Scope

Classical facts, the questions, previously computed cases and earlier work are attributed in [Sources.md](Sources.md) and the [paper](Paper/Pentagons.pdf). The principal contribution presented here is the uniform rational construction, its formal proof and its use in an induced-length classification. These descriptions concern the work done in this project. They do not establish priority. The external Lean receipts cover the named statements at the indicated commits. Human review of the interpretations and questions of priority remains open.
