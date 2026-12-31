/-
Consequences of `InducedCycles.lean` for the arithmetic set `InT`.
Initiated by Jonathan Radeck. Lean text: Claude Opus 5.6.
-/
import InducedCycles
import TriangleObstruction

/-!
# Lengths of induced cycles for the integers of the pentagon files
-/

open SimpleGraph UnitDistanceSpace RationalPentagons

namespace InducedCycles

/-- A symmetric pentagon at a distance in `InT`: exactly the lengths from four on. -/
theorem lengths_inT {t n : ℕ} (ht : InT t) (h : SymmetricFive t) :
    HasInducedCycle (graph t) n ↔ 4 ≤ n :=
  symmetric_lengths h (triangle_free ht)

/-- Squared distance two: all lengths from three on. -/
theorem lengths_two {n : ℕ} : HasInducedCycle (graph 2) n ↔ 3 ≤ n := by
  refine ⟨fun h => h.1, fun hn => ?_⟩
  have e (x y : Point) (h : RationalPentagons.sq (x - y) = 2) : (graph 2).Adj x y :=
    ⟨by norm_num, by exact_mod_cast h⟩
  have h₁ := e 0 ![1, 1, 0] (by norm_num [RationalPentagons.sq, RationalPentagons.dot,
    Fin.sum_univ_succ])
  have h₂ := e ![1, 1, 0] ![1, 0, 1] (by norm_num [RationalPentagons.sq, RationalPentagons.dot,
    Fin.sum_univ_succ])
  have h₃ := e ![1, 0, 1] 0 (by norm_num [RationalPentagons.sq, RationalPentagons.dot,
    Fin.sum_univ_succ])
  rw [graph_eq] at h₁ h₂ h₃ ⊢
  exact all_of_triangle le_rfl h₁ h₂ h₃ hn

end InducedCycles
