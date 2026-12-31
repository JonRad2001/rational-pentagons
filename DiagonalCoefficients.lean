import ConicResidues

/-!
# The coefficients after diagonalization

A point on the first conic supplies a pair of positive odd integers
D and c. The identities modulo E and p show that −D is a square
unit modulo c. This is the key to a second independent use of
Dirichlet's theorem.
-/

namespace RationalPentagons

variable {m p : ℕ} {r v w : ℤ}

def factorE (r w : ℤ) := w^2 - 5*r^2

def factorH (m p : ℕ) (v w : ℤ) := (p : ℤ)*v^2 - 2*m*w^2

def diagD (m p : ℕ) (r v w : ℤ) :=
  2*(m : ℤ)*(factorE r w)^2*(factorH m p v w)^2 + p*m^2*v^2*w^6

def diagC (p : ℕ) (r w : ℤ) := (p : ℤ)*factorE r w

theorem Ready.factor (h : Ready m p r v w) : 16*factorE r w = w^2 + 5*p*v^2 := by
  unfold factorE
  linear_combination -5*h.eqn

theorem Ready.e_pos (h : Ready m p r v w) : 0 < factorE r w := by
  have hw := sq_pos_of_ne_zero h.w_ne
  have hp : 0 ≤ (5 : ℤ)*p*v^2 := by positivity
  linarith [h.factor]

theorem Ready.e_four (h : Ready m p r v w) : factorE r w % 4 = 1 := by
  obtain ⟨x,hx⟩ := h.even
  obtain ⟨y,hy⟩ := h.odd
  have he : factorE r w = 4*(y^2+y-5*x^2)+1 := by rw [factorE,hx,hy]; ring
  omega

theorem Ready.c_four (h : Ready m p r v w) (hp : BasePrime m p) : diagC p r w % 4 = 3 := by
  rw [diagC,Int.mul_emod, h.e_four]
  have := hp.mod4; omega

theorem Ready.d_odd (h : Ready m p r v w) (hp : BasePrime m p) (hm : Odd m) :
    Odd (diagD m p r v w) := by
  have hx : Odd ((p : ℤ)*m^2*v^2*w^6) :=
    ((((Int.odd_coe_nat _).mpr hp.odd).mul ((Int.odd_coe_nat _).mpr hm).pow).mul
      h.v_odd.pow).mul h.odd.pow
  apply Even.add_odd _ hx
  exact (((even_two.mul_right _).mul_right _).mul_right _)

theorem Ready.d_pos (h : Ready m p r v w) (hp : BasePrime m p) (hm : Odd m) :
    0 < diagD m p r v w := by
  have := hp.prime.pos
  have := hm.pos
  have := h.w_ne
  have := h.v_ne
  unfold diagD; positivity

theorem d_multiple (m p : ℕ) (r v w : ℤ) : (m : ℤ) ∣ diagD m p r v w := by
  exact ⟨2*(factorE r w)^2*(factorH m p v w)^2 + p*m*v^2*w^6,by unfold diagD; ring⟩

theorem Ready.e_mod (h : Ready m p r v w) : (m : ℤ) ∣ 4*factorE r w + w^2 := by
  rw [show 4*factorE r w + w^2 = -5*(4*r^2-w^2) by unfold factorE; ring]
  exact dvd_mul_of_dvd_right h.mod_m _

theorem Ready.c_mod (h : Ready m p r v w) (hp : BasePrime m p) :
    (m : ℤ) ∣ 4*diagC p r w - w^2 := by
  rw [show 4*diagC p r w - w^2 = (p+1 : ℤ)*(4*factorE r w) - (4*factorE r w+w^2)
    by unfold diagC; ring]
  exact (dvd_mul_of_dvd_left hp.neg_m _).sub h.e_mod

theorem Ready.e_unit_m (h : Ready m p r v w) : IsCoprime (m : ℤ) (factorE r w) := by
  have H : -(w^2) ≡ 4*factorE r w [ZMOD (m : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simpa using h.e_mod)
  exact (coprime_mod H h.unit_m.pow_right.neg_right).of_isCoprime_of_dvd_right
    (dvd_mul_left _ _)

theorem Ready.e_unit_p (h : Ready m p r v w) (hp : BasePrime m p) :
    IsCoprime (p : ℤ) (factorE r w) := by
  have H : w^2 ≡ 16*factorE r w [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd,h.factor,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact (coprime_mod H (h.unit_p hp).pow_right).of_isCoprime_of_dvd_right (dvd_mul_left _ _)

theorem Ready.e_unit_rw (h : Ready m p r v w) : IsCoprime (factorE r w) (r*w) := by
  rw [factorE]
  apply IsCoprime.mul_right
  · apply IsCoprime.symm
    refine coprime_mod ?_ (h.cop.pow_right (n := 2))
    rw [Int.modEq_iff_dvd, sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  have h₅ : IsCoprime (5 : ℤ) w := h.unit.of_isCoprime_of_dvd_left
    ⟨3*m,by push_cast; ring⟩
  apply IsCoprime.symm
  refine coprime_mod ?_ ((h₅.symm.mul_right (h.cop.symm.pow_right (n := 2))).neg_right)
  simp only [Int.modEq_iff_dvd, sub_neg_eq_add,sub_add_cancel]; exact dvd_pow_self _ (by decide)

theorem Ready.d_mod_e (h : Ready m p r v w) :
    (factorE r w) ∣ (m*r*w^3)^2 + diagD m p r v w := by
  have e : (p : ℤ)*v^2 + r^2 = 3*factorE r w := by
    unfold factorE
    linear_combination h.eqn
  refine ⟨2*(m : ℤ)*factorE r w*(factorH m p v w)^2 + 3*m^2*w^6,?_⟩
  unfold diagD
  linear_combination ↑m^2*w^6*e

theorem Ready.d_unit_e (h : Ready m p r v w) : IsCoprime (factorE r w) (diagD m p r v w) := by
  have hr := h.e_unit_rw.of_isCoprime_of_dvd_right (dvd_mul_right _ _)
  have hw := h.e_unit_rw.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  have H : IsCoprime (factorE r w) (m*r*w^3) :=
    (h.e_unit_m.symm.mul_right hr).mul_right hw.pow_right
  refine coprime_mod ?_ (H.pow_right (n := 2)).neg_right
  simpa only [Int.modEq_iff_dvd, sub_neg_eq_add, add_comm] using h.d_mod_e

theorem BasePrime.unit_t (hp : BasePrime m p) : IsCoprime (p : ℤ) (2*m) := by
  have hc : IsCoprime (p : ℤ) 2 := by
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr hp.odd)
  obtain ⟨k,hk⟩ := hp.neg_m
  exact hc.mul_right ⟨-1,k,by linear_combination -hk⟩

theorem Ready.h_unit_p (h : Ready m p r v w) (hp : BasePrime m p) :
    IsCoprime (p : ℤ) (factorH m p v w) := by
  refine coprime_mod ?_ (hp.unit_t.mul_right ((h.unit_p hp).pow_right (n := 2))).neg_right
  simp only [factorH, Int.modEq_iff_dvd, sub_neg_eq_add, sub_add_cancel]; exact dvd_mul_right _ _

theorem Ready.d_unit_p (h : Ready m p r v w) (hp : BasePrime m p) :
    IsCoprime (p : ℤ) (diagD m p r v w) := by
  have hc : IsCoprime (p : ℤ) (2*m*(factorE r w)^2*(factorH m p v w)^2) :=
    (hp.unit_t.mul_right (h.e_unit_p hp).pow_right).mul_right (h.h_unit_p hp).pow_right
  refine coprime_mod ?_ hc
  rw [Int.modEq_iff_dvd,diagD, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

theorem BasePrime.d_mod_p (hp : BasePrime m p) (hm : Odd m) (r v w : ℤ) :
    ∃ x : ℤ, (p : ℤ) ∣ x^2 + diagD m p r v w := by
  obtain ⟨x,k,hk⟩ := hp.split hm
  push_cast at hk
  refine ⟨x*factorE r w*factorH m p v w,
    k*(factorE r w)^2*(factorH m p v w)^2 + m^2*v^2*w^6,?_⟩
  unfold diagD
  linear_combination (factorE r w)^2*(factorH m p v w)^2*hk

/-- Congruence data needed to solve two further conics simultaneously. -/
structure PairData (m c D : ℕ) : Prop where
  odd : Odd D
  mod4 : c % 4 = 3
  cop : IsCoprime (c : ℤ) D
  dvd : m ∣ D
  split : Split D c
  inverse : ∃ s : ℤ, (m : ℤ) ∣ c*s^2-1

theorem Ready.inv (h : Ready m p r v w) (hp : BasePrime m p) :
    ∃ s : ℤ, (m : ℤ) ∣ diagC p r w*s^2-1 := by
  obtain ⟨a,b,he⟩ := h.unit_m
  obtain ⟨k,hk⟩ := h.c_mod hp
  refine ⟨2*b,k*b^2-a*(b*w+1),?_⟩
  linear_combination b^2 * hk + (b*w+1)*he

theorem Ready.pair (h : Ready m p r v w) (hp : BasePrime m p) (hm : Odd m) :
    ∃ c D : ℕ, (c : ℤ) = diagC p r w ∧ (D : ℤ) = diagD m p r v w ∧
      PairData m c D := by
  have hc : 0 < diagC p r w := mul_pos (by exact_mod_cast hp.prime.pos) h.e_pos
  let c := (diagC p r w).natAbs
  let D := (diagD m p r v w).natAbs
  have ec : (c : ℤ) = diagC p r w := Int.natAbs_of_nonneg hc.le
  have ed : (D : ℤ) = diagD m p r v w := Int.natAbs_of_nonneg (h.d_pos hp hm).le
  refine ⟨c,D,ec,ed,?_,?_,?_,?_,?_,?_⟩
  · rw [← Int.odd_coe_nat,ed]; exact h.d_odd hp hm
  · have := h.c_four hp; omega
  · rw [ec,ed]; exact (h.d_unit_p hp).mul_left h.d_unit_e
  · rw [← Int.natCast_dvd_natCast,ed]; exact d_multiple _ _ _ _ _
  · have he := Int.natAbs_of_nonneg h.e_pos.le
    have ee : c = p * (factorE r w).natAbs := by
      apply (Nat.cast_injective (R := ℤ))
      rw [ec, Nat.cast_mul,he, diagC]
    rw [ee]
    refine Split.mul ?_ ?_ (by rw [he]; exact h.e_unit_p hp)
    · rw [Split,ed]; exact hp.d_mod_p hm r v w
    rw [Split,ed,he]; exact ⟨_,h.d_mod_e⟩
  rw [ec]; exact h.inv hp

end RationalPentagons
