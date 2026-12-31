import InducedCyclesApplications
import ExceptionalCases

/-!
# Chordless cycles at the sixteen squared lengths in Table T₁

The statement is given both in terms of the distance graph and in terms
of injective rational coordinates. All arguments here are unconditional.
-/

open SimpleGraph RationalPentagons InducedCycles

namespace RationalPentagons

theorem exceptional_lengths {t n : ℕ} (ht : t ∈ exceptional) :
    HasInducedCycle (graph t) n ↔ 4 ≤ n := by
  exact lengths_of_oddGirth_five (all_exceptional ht).2

/-- In coordinates the only pairs at squared length t are consecutive. -/
theorem exceptional_coordinates {t n : ℕ} (ht : t ∈ exceptional) :
    (3 ≤ n ∧ ∃ P : Fin n → Point, Function.Injective P ∧ ∀ i j : Fin n,
      (P i ≠ P j ∧ ∑ k, (P i k - P j k) ^ 2 = (t : ℚ)) ↔
        (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) ↔ 4 ≤ n := by
  change HasInducedCycle (distanceGraph ℚ 3 (t : ℚ)) n ↔ _
  rw [← graph_eq]
  exact exceptional_lengths ht

/-- Scaling by a nonzero field element is a graph isomorphism. -/
def scaleIso {K : Type*} [Field K] {d : ℕ} (t a : K) (ha : a ≠ 0) :
    distanceGraph K d t ≃g distanceGraph K d (a ^ 2 * t) where
  toEquiv := Equiv.smulRight ha
  map_rel_iff' := by
    intro x y
    change (_ ≠ _ ∧ ∑ k, (a * x k - a * y k) ^ 2 = a ^ 2 * t) ↔ (x ≠ y ∧ ∑ k, (x k - y k) ^ 2 = t)
    simp only [ne_eq, Equiv.apply_eq_iff_eq, ← mul_sub, mul_pow, ← Finset.mul_sum, mul_right_inj' (pow_ne_zero 2 ha)]

theorem scale_induced {K : Type*} [Field K] {d n : ℕ} (t a : K) (ha : a ≠ 0) :
    HasInducedCycle (distanceGraph K d (a ^ 2 * t)) n ↔
      HasInducedCycle (distanceGraph K d t) n := by
  rw [hasInducedCycle_iff, hasInducedCycle_iff]
  have e := scaleIso (d := d) t a ha
  exact and_congr_right (fun _ => ⟨fun h => h.trans e.symm.isIndContained,
    fun h => h.trans e.isIndContained⟩)

/-- This covers the full rational square classes, without a prime hypothesis. -/
theorem exceptional_square_classes {t n : ℕ} (ht : t ∈ exceptional)
    (a : ℚ) (ha : a ≠ 0) :
    HasInducedCycle (distanceGraph ℚ 3 (a ^ 2 * t)) n ↔ 4 ≤ n := by
  rw [scale_induced _ a ha, ← graph_eq]
  exact exceptional_lengths ht

end RationalPentagons
