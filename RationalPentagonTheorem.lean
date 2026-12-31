import ReflectedNorms
import RationalClassification

/-!
# Symmetric pentagons and odd girth in rational three-space

This construction is unconditional. Neither a simultaneous prime
principle nor any other external hypothesis is used. It applies to
the full set T of Brouwer, Joe and Noble, including nonsquarefree t.
-/

open UnitDistanceSpace
namespace RationalPentagons

/-- Equal heights can only occur at a repeated index or along an edge. -/
theorem height_test (a b t : ℚ) (ht : 0 < t) (hab : a ≤ b) (hs : a+b = t/2)
    (i j : Fin 5) (he : (![0, a, a+b, a+2*b, t] : Fin 5 → ℚ) i =
      ![0, a, a+b, a+2*b, t] j) :
    i = j ∨ i+1 = j ∨ j+1 = i := by
  fin_cases i <;> fin_cases j <;> first | decide | skip
  all_goals norm_num at he
  all_goals (exfalso; linarith)

theorem distinct_ordered {t : ℕ} (ht : 0 < t) {e u v : Point} {x y : ℚ}
    (he : sq e = t) (hu : dot e u = 0) (hv : dot e v = 0)
    (hxy : x+y = 1/2) (hle : x ≤ y)
    (edge : ∀ i, (graph t).Adj (corners e u v x y i) (corners e u v x y (i+1))) :
    Function.Injective (corners e u v x y) := by
  intro i j h
  have hh : (dot e ∘ corners e u v x y) i = (dot e ∘ corners e u v x y) j :=
    congrArg (dot e) h
  rw [corner_heights he hu hv,add_mul,add_mul,mul_assoc] at hh
  have hs : x*t+y*t = (t : ℚ)/2 := by rw [← add_mul,hxy]; ring
  rcases height_test (x*t) (y*t) t (by positivity)
      (mul_le_mul_of_nonneg_right hle (by positivity)) hs i j hh with h₁ | h₂ | h₃
  · exact h₁
  · subst j; exact ((edge i).ne h).elim
  subst i; exact ((edge j).ne h.symm).elim

/-- A symmetric five-cycle for every twice-odd squared length. -/
theorem symmetric_twice_odd {m : ℕ} (hm : Odd m) : SymmetricFive (2*m) := by
  obtain ⟨x,y,hle,hxy,e,u,v,he,hu,hv,h₁,h₂⟩ := ordered_projections hm
  have ht : 0 < 2*m := Nat.mul_pos (by decide) hm.pos
  have hE := corner_edges ht he hu hv h₁ h₂ hxy
  refine ⟨corners e u v x y, distinct_ordered ht he hu hv hxy hle hE,hE,?_,?_⟩
  · apply bisects (e := e) (a := (x + y) • e + (u + v))
    rw [dot_add, dot_scale, dot_add, hu, hv, hxy, sq]
    ring
  apply bisects (e := e) (a := (1 / 2 : ℚ) • ((x • e + u) + ((x + 2 * y) • e + u)))
  rw [dot_scale, dot_add, dot_add, dot_add, dot_scale, dot_scale, hu, sq]
  linear_combination dot e e * hxy

/-- In particular, Questions 2 and 3 of Joe and Noble hold on their
squarefree subset of the set T used here. -/
theorem symmetric_inT {t : ℕ} (ht : InT t) : SymmetricFive t := by
  have h := ht.1
  have hm : Odd (t/2) := by rw [Nat.odd_iff]; omega
  simpa only [show 2*(t/2) = t by omega] using symmetric_twice_odd hm

/-- Conjecture 2 of Brouwer, Joe and Noble in its full stated range. -/
theorem brouwer_joe_noble (t : ℕ) (ht : InT t) : oddGirth (graph t) = 5 := by
  exact oddGirth_eq_five (girth_le_of_symmetric (symmetric_inT ht)) (triangle_free ht)

open InducedCycles

/-- All rational distances at which the shortest odd cycle has length five. -/
theorem five_iff {t : ℚ} (ht : 0 < t) :
    oddGirth (distanceGraph ℚ 3 t) = 5 ↔ Odd (padicValRat 2 t) ∧ OddInert t := by
  exact oddGirth_rat_five brouwer_joe_noble ht

open Classical in
/-- Complete odd-girth classification, including irrational edge lengths
with positive rational square. -/
theorem rational_odd_girth {t : ℚ} (ht : 0 < t) :
    oddGirth (distanceGraph ℚ 3 t) =
      if Even (padicValRat 2 t) then ⊤ else if OddInert t then 5 else 3 := by
  exact oddGirth_rat brouwer_joe_noble ht

open Classical in
/-- The full induced-cycle spectrum at every positive rational squared distance. -/
theorem rational_induced_lengths {t : ℚ} (ht : 0 < t) (n : ℕ) :
    HasInducedCycle (distanceGraph ℚ 3 t) n ↔
      if SevenClass t then False
      else if Even (padicValRat 2 t) then 4 ≤ n ∧ Even n
      else if OddInert t then 4 ≤ n else 3 ≤ n := by
  exact lengths_rat brouwer_joe_noble ht n

end RationalPentagons
