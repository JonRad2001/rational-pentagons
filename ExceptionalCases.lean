import TriangleObstruction

/-!
# Unconditional rational certificates for the sixteen exceptional integers

The list is exactly the one in Theorem 3 of Brouwer, Joe and Noble (2024).
We do not rely on their exhaustive computation for any positive witness or
negative triangle test. We prove statements about rational, not integral, points.
-/

open UnitDistanceSpace
namespace RationalPentagons

def exceptional : List ℕ :=
  [22, 58, 70, 82, 142, 190, 298, 330, 358, 382, 478, 658, 742, 862, 1222, 1978]

theorem inT_of_simple_factor {t : ℕ} (ht : t % 4 = 2) (p q : ℕ)
    (hp : p.Prime) (ho : Odd p) (h3 : p % 3 = 2) (he : t = p * q)
    (hq : ¬ p ∣ q) : InT t := by
  have := Fact.mk hp
  refine ⟨ht,p,hp,ho,h3,?_⟩
  have hq' : q ≠ 0 := by intro h; rw [h] at hq; simp at hq
  rw [he,padicValNat.mul hp.ne_zero hq',padicValNat.eq_zero_of_not_dvd hq]
  simp

theorem extract_step {e f : Point} {t x : ℚ} (he : sq e = t)
    (hf : sq f = t) (hx : dot e f = x * t) :
    dot e (f - x • e) = 0 ∧ sq (f - x • e) = t * (1 - x ^ 2) := by
  constructor
  · rw [dot_sub, dot_scale, hx, show dot e e = t from he, sub_self]
  rw [sq_sub, dot_scale, dot_flip f e, hx, sq_scale, he, hf]
  ring

/-- A compact rational certificate with just three vectors. -/
theorem witness {t : ℕ} (ht : InT t) (e f g : Point)
    (h : sq e = t ∧ sq f = t ∧ sq g = t ∧ 0 < dot e f ∧ 0 < dot e g ∧
      2 * (dot e f + dot e g) = t) :
    SymmetricFive t ∧ oddGirth (graph t) = 5 := by
  obtain ⟨he,hf,hg,hx,hy,hxy⟩ := h
  have ht' : 0 < t := by have := ht.1; omega
  have h₀ : (0 : ℚ) < t := by positivity
  obtain ⟨h₁,h₂⟩ := extract_step he hf (div_mul_cancel₀ _ h₀.ne').symm
  obtain ⟨h₃,h₄⟩ := extract_step he hg (div_mul_cancel₀ _ h₀.ne').symm
  have hsum : dot e f / t + dot e g / t = (1/2 : ℚ) := by
    rw [← add_div, div_eq_div_iff h₀.ne' (by norm_num)]
    linarith
  have hs := symmetric_of_projections ht' (div_pos hx h₀) (div_pos hy h₀) hsum
    ⟨e, _, _, he, h₁, h₃, h₂, h₄⟩
  exact ⟨hs, oddGirth_eq_five (girth_le_of_symmetric hs) (triangle_free ht)⟩

theorem case_22 : SymmetricFive 22 ∧ oddGirth (graph 22) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 11 2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![2, 3, 3] ![13/3, -2/3, -5/3] ![2/3, 13/3, -5/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_58 : SymmetricFive 58 ∧ oddGirth (graph 58) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 29 2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![0, 3, 7] ![0, -33/5, 19/5] ![-9/5, 37/5, 0]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_70 : SymmetricFive 70 ∧ oddGirth (graph 70) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 5 14 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![3, 5, 6] ![-5, 6, 3] ![-3, -5, 6]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_82 : SymmetricFive 82 ∧ oddGirth (graph 82) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 41 2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![0, 1, 9] ![20/3, 17/3, 7/3] ![-17/3, -20/3, 7/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_142 : SymmetricFive 142 ∧ oddGirth (graph 142) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 71 2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![5, 6, 9] ![34/3, -11/3, 1/3] ![-1/3, 34/3, -11/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_190 : SymmetricFive 190 ∧ oddGirth (graph 190) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 5 38 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![3, 9, 10] ![-23/3, 34/3, -5/3] ![41/3, -5/3, 2/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_298 : SymmetricFive 298 ∧ oddGirth (graph 298) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 149 2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![0, 3, 17] ![44/3, -11/3, 25/3] ![-25/3, -44/3, 11/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_330 : SymmetricFive 330 ∧ oddGirth (graph 330) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 5 66 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![4, 5, 17] ![20/3, 49/3, -13/3] ![-41/3, -8/3, 35/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_358 : SymmetricFive 358 ∧ oddGirth (graph 358) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 179 2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![3, 5, 18] ![-2/3, -43/3, 37/3] ![-55/3, 1/3, 14/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_382 : SymmetricFive 382 ∧ oddGirth (graph 382) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 191 2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![3, 7, 18] ![-15, 11, 6] ![-18, -3, 7]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_478 : SymmetricFive 478 ∧ oddGirth (graph 478) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 239 2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![1, 6, 21] ![-19, 9, 6] ![21, 6, 1]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_658 : SymmetricFive 658 ∧ oddGirth (graph 658) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 47 14 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![1, 9, 24] ![67/3, 37/3, 8/3] ![-4/3, -65/3, 41/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_742 : SymmetricFive 742 ∧ oddGirth (graph 742) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 53 14 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![2, 3, 27] ![46/3, 61/3, 29/3] ![53/3, -62/3, 5/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_862 : SymmetricFive 862 ∧ oddGirth (graph 862) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 431 2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![3, 18, 23] ![58/3, -55/3, 37/3] ![53/3, 70/3, -7/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_1222 : SymmetricFive 1222 ∧ oddGirth (graph 1222) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 47 26 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![3, 22, 27] ![103/3, 17/3, -10/3] ![-65/3, 82/3, -7/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

theorem case_1978 : SymmetricFive 1978 ∧ oddGirth (graph 1978) = 5 := by
  apply witness (inT_of_simple_factor (by decide) 23 86 (by norm_num) (by decide)
    (by decide) (by decide) (by decide))
    ![4, 21, 39] ![-116/3, 65/3, -11/3] ![-25/3, 131/3, -4/3]
  norm_num [sq, dot, Fin.sum_univ_succ]

/-- Each of the sixteen integers in Table T₁ has a symmetric rational
pentagon and rational odd girth exactly five. There is no prime-value
hypothesis in this theorem. -/
theorem all_exceptional {t : ℕ} (ht : t ∈ exceptional) :
    SymmetricFive t ∧ oddGirth (graph t) = 5 := by
  simp only [exceptional, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [case_22, case_58, case_70, case_82, case_142,
    case_190, case_298, case_330, case_358, case_382,
    case_478, case_658, case_742, case_862, case_1222,
    case_1978]

end RationalPentagons
