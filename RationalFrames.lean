import TriangleObstruction

/-!
# An orthogonal frame from one prime

We choose a prime p congruent to 3 modulo 32 and to −1 modulo 15m.
Over the rationals, p is both a sum a²+2b² and the leading coefficient
in a representation p r²+s²=m. These two conics produce a common axis
for two transverse vectors without a further auxiliary prime.
-/

open UnitDistanceSpace
open scoped NumberTheorySymbols

namespace RationalPentagons

structure BasePrime (m p : ℕ) : Prop where
  prime : p.Prime
  mod32 : p % 32 = 3
  neg : (↑(15 * m : ℕ) : ℤ) ∣ (p : ℤ) + 1

variable {m p : ℕ}

theorem base_prime (hm : Odd m) : ∃ p, BasePrime m p := by
  have hM : Odd (15 * m) := (by decide : Odd 15).mul hm
  have hc : IsCoprime (↑(15 * m : ℕ) : ℤ) 32 := by
    have h : Nat.Coprime (15 * m) 32 := Nat.Coprime.pow_right 5 (Nat.coprime_two_right.mpr hM)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr h
  obtain ⟨k, hk, hk'⟩ := crtZ hc (-1) 3
  have h₁ : IsCoprime k (↑(15 * m : ℕ) : ℤ) := by
    obtain ⟨j,hj⟩ := hk
    exact ⟨-1,j,by linear_combination -hj⟩
  have h₂ : IsCoprime k 32 := by
    obtain ⟨j,hj⟩ := hk'
    exact ⟨11,-11*j-1,by linear_combination 11 * hj⟩
  obtain ⟨p, -, hp, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq 32
    (q := 15 * m * 32) (a := k) (by have := hm.pos; positivity)
    (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact h₁.mul_right h₂)
  have h : (↑(15 * m : ℕ) : ℤ) * 32 ∣ (p : ℤ) - k := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Int.ModEq.dvd he.symm
  have h₃ := (dvd_trans (dvd_mul_left _ _) h).add hk'
  have h₄ := (dvd_trans (dvd_mul_right _ _) h).add hk
  exact ⟨p, hp, by omega, by simpa [← add_assoc] using h₄⟩

theorem BasePrime.odd (h : BasePrime m p) : Odd p := by
  rw [Nat.odd_iff]
  have := h.mod32; omega

theorem BasePrime.mod4 (h : BasePrime m p) : p % 4 = 3 := by
  have := h.mod32; omega

theorem BasePrime.neg_m (h : BasePrime m p) : (m : ℤ) ∣ (p : ℤ) + 1 := by
  exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) h.neg

theorem BasePrime.jac_m (h : BasePrime m p) (hm : Odd m) : J(m | p) = 1 := by
  rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hm) (Nat.odd_iff.mp h.odd)]
  have hn : (m : ℤ) ∣ (p : ℤ) - -1 := by simpa using h.neg_m
  rw [jacobiSym.mod_left' (emod_eq_of_dvd_sub hn), small_jacobi hm (u := -1) (by decide), h.mod4]
  have ho : m % 2 = 1 := Nat.odd_iff.mp hm
  have hc : m % 8 = 1 ∧ m % 4 = 1 ∨ m % 8 = 3 ∧ m % 4 = 3 ∨
      m % 8 = 5 ∧ m % 4 = 1 ∨ m % 8 = 7 ∧ m % 4 = 3 := by omega
  rcases hc with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> norm_num

theorem BasePrime.jac_two (h : BasePrime m p) : J(-2 | p) = 1 := by
  rw [small_jacobi h.odd (u := -2) (by decide), show p % 8 = 3 by have := h.mod32; omega]
  norm_num

theorem BasePrime.split (h : BasePrime m p) (hm : Odd m) : Split (2 * m) p := by
  have hj : J(-(↑(2 * m : ℕ) : ℤ) | p) = 1 := by
    push_cast
    rw [← neg_mul, jacobiSym.mul_left, h.jac_two, h.jac_m hm, one_mul]
  obtain ⟨u,hu⟩ := exists_sqrt h.prime hj
  exact ⟨u, by simpa using hu⟩

theorem BasePrime.jac_three (h : BasePrime m p) : J(3 | p) = 1 := by
  have ht : (3 : ℤ) ∣ (p : ℤ) + 1 := dvd_trans (by push_cast; exact ⟨5 * m, by ring⟩) h.neg
  rw [jacobiSym.mod_right 3 h.odd]
  norm_num [show p % 12 = 11 by have := h.mod4; omega]

theorem BasePrime.nonsq (h : BasePrime m p) : ¬ IsSquare p := by
  have hp := h.mod4
  rintro ⟨k, rfl⟩
  rw [Nat.mul_mod] at hp
  have hn := Nat.mod_lt k (by decide : 0 < 4)
  interval_cases k % 4 <;> norm_num at hp

theorem BasePrime.frame_f (h : BasePrime m p) :
    ∃ a b : ℚ, a ^ 2 + 2 * b ^ 2 = p := by
  obtain ⟨u,hu⟩ := exists_sqrt h.prime h.jac_two
  have ho := h.mod4
  exact norm_of_roots (t := 2) rfl h.prime.pos ⟨u, by simpa using hu⟩ 1 (by norm_num; omega)

theorem BasePrime.frame_e (h : BasePrime m p) (hm : Odd m) :
    ∃ r s : ℚ, (p : ℚ) * r ^ 2 + s ^ 2 = m := by
  obtain ⟨u,hu⟩ := exists_sqrt h.prime (h.jac_m hm)
  obtain ⟨k,hk⟩ := h.neg_m
  have hc : IsCoprime (p : ℤ) m := ⟨-1,k,by linear_combination -hk⟩
  simpa only [Nat.cast_one, one_mul] using
    conic_rat (a := p) (b := 1) (c := m) h.prime.pos one_pos hm.pos
      (by rw [Nat.cast_one]; exact isCoprime_one_right) hc
      (by rw [Nat.cast_one]; exact isCoprime_one_left) (fun g => h.nonsq (by simpa using g.1)) u 0 1
      (by simpa using hu) (by simp) (by simp [hk])

/-- A common frame for the binary norm planes. -/
theorem BasePrime.frame (h : BasePrime m p) (hm : Odd m) :
    ∃ e f : Point, sq e = (↑(2 * m : ℕ) : ℚ) ∧ sq f = p ∧ dot e f = 0 := by
  obtain ⟨a,b,ha⟩ := h.frame_f
  obtain ⟨r,s,hr⟩ := h.frame_e hm
  refine ⟨![2*b*r,s-a*r,-s-a*r], ![a,b,b], ?_, ?_, ?_⟩
  all_goals simp [sq, dot, Fin.sum_univ_succ]
  · linear_combination 2 * r ^ 2 * ha + 2 * hr
  · linear_combination ha
  ring

/-- Values represented by the rational norm form for j²=−t. -/
def Value (t z : ℚ) : Prop := ∃ a b : ℚ, a ^ 2 + t * b ^ 2 = z

theorem Value.mul {t x y : ℚ} (h : Value t x) (g : Value t y) : Value t (x * y) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨c,d,rfl⟩ := g
  exact ⟨a*c-t*b*d, a*d+b*c, by ring⟩

theorem value_square (t a : ℚ) : Value t (a ^ 2) := by
  exact ⟨a,0,by ring⟩

def Multiple (t p z : ℚ) : Prop := ∃ y : ℚ, Value t y ∧ z = p * y

theorem Multiple.mul {t p x y : ℚ} (h : Multiple t p x) (g : Value t y) :
    Multiple t p (x * y) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z*y, hz.mul g, mul_assoc _ _ _⟩

theorem transverse {e f : Point} {p t x : ℚ} (he : sq e = t)
    (hf : sq f = p) (hef : dot e f = 0) (h : Multiple t p (1 - x ^ 2)) :
    ∃ u : Point, dot e u = 0 ∧ sq u = t * (1 - x ^ 2) := by
  obtain ⟨z,⟨a,b,rfl⟩,hz⟩ := h
  refine ⟨(t*b) • f + a • cross e f, ?_, ?_⟩
  · rw [dot_add, dot_scale, dot_scale, hef, cross_perp]; ring
  rw [sq_add, sq_scale, sq_scale, hf, cross_sq, he, hf, hef, hz]
  have hc : dot f (cross e f) = 0 := by
    simp [dot, cross, Fin.sum_univ_succ]; ring
  rw [dot_scale, dot_flip, dot_scale, dot_flip, hc]
  ring

theorem BasePrime.projections (h : BasePrime m p) (hm : Odd m) {x y : ℚ}
    (hx : Multiple (↑(2*m : ℕ) : ℚ) p (1 - x ^ 2))
    (hy : Multiple (↑(2*m : ℕ) : ℚ) p (1 - y ^ 2)) : Projections (2*m) x y := by
  obtain ⟨e,f,he,hf,hef⟩ := h.frame hm
  obtain ⟨u,hu,hu'⟩ := transverse he hf hef hx
  obtain ⟨v,hv,hv'⟩ := transverse he hf hef hy
  exact ⟨e,u,v,he,hu,hv,hu',hv'⟩

end RationalPentagons
