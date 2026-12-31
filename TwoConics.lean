import DiagonalCoefficients

/-!
# A second prime for two simultaneous conics

A single arithmetic progression gives both required norm equations.
The moduli may have repeated prime factors.
-/

open UnitDistanceSpace
open scoped NumberTheorySymbols

namespace RationalPentagons

variable {m c D l : ℕ}

theorem PairData.jac_c (h : PairData m c D) : J(-(D : ℤ) | c) = 1 := by
  obtain ⟨x,hx⟩ := h.split
  have he : -(D : ℤ) ≡ x^2 [ZMOD (c : ℤ)] := Int.modEq_iff_dvd.mpr (by simpa using hx)
  rw [jacobiSym.mod_left' he]
  apply jacobiSym.sq_one'
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ((coprime_mod he h.cop.neg_right).of_isCoprime_of_dvd_right
    (dvd_pow_self _ (by decide : 2 ≠ 0))).symm

/-- Reciprocity transfers the square class from c to the new prime. -/
theorem PairData.split_d (h : PairData m c D) (hl : l.Prime) (hl4 : l % 4 = 3)
    (hd : (D : ℤ) ∣ (l : ℤ)-c) : Split D l := by
  have hc := h.mod4
  have hh : (4 : ℤ) ∣ (l : ℤ) - c := by omega
  have hco : IsCoprime (4 : ℤ) D := by
    have H : Nat.Coprime 4 D := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr h.odd)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr H
  have he : c ≡ l [MOD 4*D] := by
    rw [Nat.modEq_iff_dvd]
    simpa using hco.mul_dvd hh hd
  have hj : J(-(D : ℤ) | l) = 1 := by
    rw [jacobiSym.mod_right _ (show Odd l by rw [Nat.odd_iff]; omega),
      Int.natAbs_neg, Int.natAbs_natCast, ← (show c % (4*D) = l % (4*D) from he)]
    have hc' : Odd c := by rw [Nat.odd_iff]; omega
    simpa only [Int.natAbs_neg,Int.natAbs_natCast] using
      (jacobiSym.mod_right (-(D : ℤ)) hc').symm.trans h.jac_c
  obtain ⟨x,hx⟩ := exists_sqrt hl hj
  exact ⟨x,by simpa using hx⟩

theorem PairData.root_t (h : PairData m c D) (hm : Odd m) (hl : Odd l)
    (hd : (D : ℤ) ∣ (l : ℤ)-c) :
    ∃ s : ℤ, (↑(2*m : ℕ) : ℤ) ∣ l*s^2-1 := by
  obtain ⟨u,hu⟩ := h.inverse
  have hc : IsCoprime (m : ℤ) 2 := by
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr hm)
  obtain ⟨s,hs,hs'⟩ := crtZ hc u 1
  refine ⟨s,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply hc.symm.mul_dvd
  · have hh := ((Int.modEq_iff_dvd.mpr hs').pow 2).mul_left (l : ℤ)
    have he := Int.modEq_iff_dvd.mp hh
    have := Int.odd_iff.mp ((Int.odd_coe_nat _).mpr hl)
    norm_num at he; omega
  apply Int.modEq_iff_dvd.mp
  apply (Int.modEq_iff_dvd.mpr hu).trans
  exact (Int.modEq_iff_dvd.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr h.dvd) hd)).mul
    ((Int.modEq_iff_dvd.mpr hs).pow 2)

theorem PairData.split_t (h : PairData m c D) (hm : Odd m) (hl : l.Prime)
    (hd : (D : ℤ) ∣ (l : ℤ)-c) (hl8 : l % 8 = if m % 4 = 1 then 3 else 7) :
    Split (2*m) l := by
  have hl4 : l % 4 = 3 := by split_ifs at hl8 <;> omega
  have ho : Odd l := by rw [Nat.odd_iff]; omega
  obtain ⟨s,hs⟩ := h.root_t hm ho hd
  have hs' : (m : ℤ) ∣ l*s^2-1 :=
    dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hs
  have hj : J(l | m) = 1 := by
    have hk : J(l | m)*J(s | m)^2 = 1 := by
      rw [← jacobiSym.pow_left, ← jacobiSym.mul_left, jacobiSym.mod_left' (emod_eq_of_dvd_sub hs')]
      simp
    have hh : IsCoprime s (m : ℤ) := by
      obtain ⟨k,hk⟩ := hs'
      exact ⟨l*s,-k,by linear_combination hk⟩
    simpa only [jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp hh), mul_one] using hk
  have hk : J(-(↑(2*m : ℕ) : ℤ) | l) = 1 := by
    push_cast
    rw [← neg_mul, jacobiSym.mul_left, ← jacobiSym.quadratic_reciprocity_if
      (Nat.odd_iff.mp hm) (Nat.odd_iff.mp ho), hj, small_jacobi ho (u := -2) (by decide),hl4]
    have := Nat.odd_iff.mp hm
    have hn : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases hn with hh | hh <;> rw [hl8] <;> norm_num [hh]
  obtain ⟨x,hx⟩ := exists_sqrt hl hk
  exact ⟨x,by simpa using hx⟩

theorem nonsquare_product (hl : l.Prime) (hc : 0 < c) (h : c < l) :
    ¬ IsSquare (c*l) := by
  rintro ⟨r, hr⟩
  have hd : l ∣ r := (hl.dvd_mul.mp (by rw [← hr]; exact dvd_mul_left _ _)).elim id id
  obtain ⟨u,rfl⟩ := hd
  have hs : c = l*u^2 := by
    apply mul_right_cancel₀ hl.ne_zero
    rw [hr]; ring
  exact h.not_ge (Nat.le_of_dvd hc ⟨_,hs⟩)

theorem PairData.root_d (h : PairData m c D) (hd : (D : ℤ) ∣ (l : ℤ)-c) :
    ∃ b : ℤ, (D : ℤ) ∣ ↑(c*l : ℕ)*b^2-1 := by
  obtain ⟨a,b,he⟩ := h.cop
  obtain ⟨k,hk⟩ := hd
  refine ⟨a,k*c*a^2-b*(a*c+1),?_⟩
  rw [Nat.cast_mul]
  linear_combination ↑c*a^2*hk + (a*c+1)*he

theorem PairData.first_norm (h : PairData m c D) (hl : l.Prime) (hb : c+D < l)
    (hd : (D : ℤ) ∣ (l : ℤ)-c) (hl4 : l % 4 = 3) : NormValue D (c*l) := by
  have hc : 0 < c := by have := h.mod4; omega
  have hcl : IsCoprime (c : ℤ) l := by
    apply IsCoprime.symm
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hl.coprime_iff_not_dvd.mpr
      (fun hh => (show c < l by omega).not_ge (Nat.le_of_dvd hc hh)))
  obtain ⟨u,hu⟩ := h.split.mul (h.split_d hl hl4 hd) hcl
  obtain ⟨b,hb'⟩ := h.root_d hd
  have hco : IsCoprime (D : ℤ) (↑(c*l : ℕ) : ℤ) := by
    obtain ⟨k,hk⟩ := hb'
    exact ⟨-k,b^2,by linear_combination hk⟩
  have hns := nonsquare_product hl hc (show c < l by omega)
  simpa only [NormValue, Nat.cast_one, one_mul] using
    conic_rat (a := 1) (b := D) (c := c*l) one_pos h.odd.pos (Nat.mul_pos hc hl.pos)
      (by rw [Nat.cast_one]; exact isCoprime_one_left)
      (by rw [Nat.cast_one]; exact isCoprime_one_left) hco
      (fun hh => hns (by simpa using hh.2.1)) 0 b u (by simp)
      (by simpa only [Nat.cast_one] using hb') (by simpa only [Nat.cast_one,one_mul] using hu)

/-- Two simultaneous representations obtained using just one new prime. -/
theorem PairData.both (h : PairData m c D) (hm : Odd m) :
    ∃ l : ℕ, l.Prime ∧ NormValue D (c*l) ∧ NormValue (2*m) l := by
  let e := if m % 4 = 1 then 3 else 7
  have he : Odd e := by unfold e; split <;> decide
  have he8 : e < 8 := by unfold e; split <;> decide
  obtain ⟨l,hl,hb,hl8,hd⟩ := exists_prime_aux h.odd h.cop he he8 (c+D)
  have hl4 : l % 4 = 3 := by unfold e at hl8; split_ifs at hl8 <;> omega
  refine ⟨l,hl,h.first_norm hl hb hd hl4,?_⟩
  obtain ⟨s,hs⟩ := h.root_t hm (show Odd l by rw [Nat.odd_iff]; omega) hd
  exact norm_of_roots (by have := Nat.odd_iff.mp hm; omega) hl.pos
    (h.split_t hm hl hd hl8) s hs

end RationalPentagons
