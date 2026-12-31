import PrimePatterns

/-!
# Symmetric five-cycles at rational squared distance

The equality tests use the perpendicular bisector in Joe and Noble
(arXiv:2303.09513, p. 10), not a planar embedding. Every vertex is rational.
The input from prime patterns is an explicit hypothesis of the last result.
-/

open UnitDistanceSpace SimpleGraph
namespace RationalPentagons

/-- Rational distance graph. The positivity guard only matters when t = 0. -/
def graph (t : ℕ) : SimpleGraph Point where
  Adj a b := 0 < t ∧ sq (a - b) = t
  symm := ⟨fun a b h => ⟨h.1, by
    rw [← h.2]
    simp only [sq, dot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring⟩⟩
  loopless := ⟨fun a h => by
    have := h.2
    simp [sq, dot] at this
    exact h.1.ne (by exact_mod_cast this)⟩

/-- Vertex 2 and the midpoint of 1 and 3 lie on the perpendicular bisector
of 0 and 4. Indices of the edges are read modulo 5. -/
def SymmetricFive (t : ℕ) : Prop :=
  ∃ P : Fin 5 → Point, Function.Injective P ∧
    (∀ i, (graph t).Adj (P i) (P (i + 1))) ∧
    sq (P 2 - P 0) = sq (P 2 - P 4) ∧
    sq ((1 / 2 : ℚ) • (P 1 + P 3) - P 0) = sq ((1 / 2 : ℚ) • (P 1 + P 3) - P 4)

theorem girth_le_of_symmetric {t : ℕ} (h : SymmetricFive t) : oddGirth (graph t) ≤ 5 := by
  obtain ⟨P, -, h, -, -⟩ := h
  have e₀ : (graph t).Adj (P 0) (P 1) := h 0
  have e₁ : (graph t).Adj (P 1) (P 2) := h 1
  have e₂ : (graph t).Adj (P 2) (P 3) := h 2
  have e₃ : (graph t).Adj (P 3) (P 4) := h 3
  have e₄ : (graph t).Adj (P 4) (P 0) := h 4
  exact oddGirth_le_of_closed_walk
    (.cons e₀ (.cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ .nil))))) (by simp; decide)

theorem dot_add (e a b : Point) : dot e (a + b) = dot e a + dot e b := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_scale (e a : Point) (r : ℚ) : dot e (r • a) = r * dot e a := by
  simp [dot, Finset.mul_sum, mul_left_comm]

theorem sq_neg (a : Point) : sq (-a) = sq a := by
  simp [sq, dot]

theorem sq_add (a b : Point) :
    sq (a + b) = sq a + 2 * dot a b + sq b := by
  simp [sq, dot, Fin.sum_univ_succ]
  ring

theorem sq_sub (a b : Point) :
    sq (a - b) = sq a - 2 * dot a b + sq b := by
  simp [sq, dot, Fin.sum_univ_succ]
  ring

theorem dot_flip (a b : Point) : dot a b = dot b a := by
  simp [dot, mul_comm]

theorem sq_scale (e : Point) (x : ℚ) : sq (x • e) = x ^ 2 * sq e := by
  simp [sq, dot, Fin.sum_univ_succ]
  ring

/-- Paired steps with opposite transverse components. -/
theorem step_lengths {e u : Point} {x t : ℚ} (he : sq e = t)
    (hu : dot e u = 0) (h : sq u = t * (1 - x ^ 2)) :
    sq (x • e + u) = t ∧ sq (x • e - u) = t := by
  rw [sq_add, sq_sub, sq_scale, he, h, dot_flip, dot_scale, dot_flip, hu]
  constructor <;> ring

theorem bisects {e a : Point} (h : dot e a = sq e / 2) :
    sq (a - 0) = sq (a - e) := by
  rw [sub_zero, sq_sub, dot_flip, h]
  ring

/-- Coordinates of the five vertices. The height of the second interior
vertex is half the closing edge. -/
def corners (e u v : Point) (x y : ℚ) : Fin 5 → Point :=
  ![0, x • e + u, (x + y) • e + (u + v), (x + 2 * y) • e + u, e]

theorem corner_heights {e u v : Point} {t : ℚ} (he : sq e = t)
    (hu : dot e u = 0) (hv : dot e v = 0) (x y : ℚ) :
    dot e ∘ corners e u v x y = ![0, x * t, (x + y) * t, (x + 2 * y) * t, t] := by
  change dot e e = t at he
  funext i
  fin_cases i <;> simp [corners, dot_add, dot_scale, hu, hv, he]
  simp [dot]

theorem distinct_corners {e u v : Point} {t x y : ℚ} (he : sq e = t)
    (hu : dot e u = 0) (hv : dot e v = 0) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1 / 2) :
    Function.Injective (corners e u v x y) := by
  apply Function.Injective.of_comp (f := dot e)
  rw [corner_heights he hu hv]
  apply StrictMono.injective
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact mul_pos hx ht
  · exact mul_lt_mul_of_pos_right (lt_add_of_pos_right x hy) ht
  · exact mul_lt_mul_of_pos_right (by linarith : x + y < x + 2 * y) ht
  · exact (mul_lt_iff_lt_one_left ht).mpr (by linarith : x + 2 * y < 1)

theorem corner_edges {e u v : Point} {t : ℕ} {x y : ℚ} (ht : 0 < t)
    (he : sq e = t) (hu : dot e u = 0) (hv : dot e v = 0)
    (h₁ : sq u = (t : ℚ) * (1 - x ^ 2)) (h₂ : sq v = (t : ℚ) * (1 - y ^ 2))
    (hxy : x + y = 1 / 2) (i : Fin 5) :
    (graph t).Adj (corners e u v x y i) (corners e u v x y (i+1)) := by
  obtain ⟨a,b⟩ := step_lengths he hu h₁
  obtain ⟨c,d⟩ := step_lengths he hv h₂
  apply Adj.symm
  refine ⟨ht, ?_⟩
  fin_cases i
  · change sq (x • e + u - 0) = _
    rwa [sub_zero]
  · change sq ((x + y) • e + (u + v) - (x • e + u)) = _
    convert c using 2
    module
  · change sq ((x + 2 * y) • e + u - ((x + y) • e + (u + v))) = _
    convert d using 2
    module
  · change sq (e - ((x + 2 * y) • e + u)) = _
    rw [show x + 2 * y = 1 - x by linarith]
    convert b using 2
    module
  · change sq (0 - e) = _
    rwa [zero_sub, sq_neg]

/-- The order +u, +v, −v, −u gives the bisector condition. -/
theorem symmetric_of_projections {t : ℕ} (ht : 0 < t) {x y : ℚ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1 / 2)
    (h : Projections t x y) : SymmetricFive t := by
  obtain ⟨e,u,v,he,hu,hv,h₁,h₂⟩ := h
  refine ⟨corners e u v x y, distinct_corners he hu hv (by positivity) hx hy hxy,
    corner_edges ht he hu hv h₁ h₂ hxy, ?_, ?_⟩
  · apply bisects (e := e) (a := (x + y) • e + (u + v))
    rw [dot_add, dot_scale, dot_add, hu, hv, hxy, sq]
    ring
  apply bisects (e := e) (a := (1 / 2 : ℚ) • ((x • e + u) + ((x + 2 * y) • e + u)))
  rw [dot_scale, dot_add, dot_add, dot_add, dot_scale, dot_scale, hu, sq]
  linear_combination dot e e * hxy

/-- Joe and Noble, Questions 2 and 3. The displayed prime-configuration
principle is the only external theorem used as a hypothesis. -/
theorem symmetric_of_prime_forms (primes : FourPrimeForms) {m : ℕ} (hm : Odd m) :
    SymmetricFive (2 * m) := by
  obtain ⟨x,y,hx,hy,hxy,h⟩ := positive_projections_of_prime_forms primes hm
  exact symmetric_of_projections (by have := hm.pos; positivity) hx hy hxy h

end RationalPentagons
