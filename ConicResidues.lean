import PrimitiveConic

/-!
# Congruences at the first conic

A reflected primitive integral point is chosen so that the third
coordinate is a unit at every selected prime. No assertion on
simultaneous prime values is needed.
-/

namespace RationalPentagons

variable {p m M : ℕ} {u v w : ℤ}

structure Ready (m p : ℕ) (r v w : ℤ) : Prop where
  eqn : 16*r^2 + p*v^2 = 3*w^2
  even : Even r
  odd : Odd w
  cop : IsCoprime r w
  unit : IsCoprime (↑(15 * m : ℕ) : ℤ) w
  congr : (↑(15 * m : ℕ) : ℤ) ∣ 4*r^2 - w^2

theorem drop_two {d u : ℤ} (hd : ¬ (8 : ℤ) ∣ d) (hu : 32 ∣ d*u) :
    8 ∣ u := by
  have lose (a b k : ℤ) (h : k ∣ a*b) (ha : ¬ 2 ∣ a) (hk : ∃ n : ℕ, k = 2^n) :
      k ∣ b := by
    obtain ⟨n,rfl⟩ := hk
    have hc : IsCoprime 2 a := by
      rw [Int.isCoprime_iff_nat_coprime, show (2 : ℤ).natAbs = 2 from rfl, Nat.coprime_two_left, Nat.odd_iff]
      omega
    exact hc.pow_left.dvd_of_dvd_mul_left h
  by_cases h1 : (2 : ℤ) ∣ d
  swap
  · have := lose d u 32 hu h1 ⟨5,rfl⟩
    omega
  obtain ⟨e,rfl⟩ := h1
  rw [mul_assoc] at hu
  have hv : (16 : ℤ) ∣ e*u := by omega
  by_cases h2 : (2 : ℤ) ∣ e
  swap
  · have := lose e u 16 hv h2 ⟨4,rfl⟩
    omega
  obtain ⟨k,rfl⟩ := h2
  rw [mul_assoc] at hv
  exact lose k u 8 (by omega) (by omega) ⟨3,rfl⟩

/-- Reflection before division through by the common factor. -/
theorem conic_reflect (h : Conic p u v w) (r s : ℤ)
    {F B : ℤ} (hF : F = r^2 + p*s^2-3) (hB : B = r*u+p*v*s-3*w) :
    Conic p (F*u-2*B*r) (F*v-2*B*s) (F*w-2*B) := by
  unfold Conic at *
  linear_combination F^2*h + 4*F*B*hB - 4*B^2*hF

/-- The properties of the reflected point before taking primitive coordinates. -/
theorem reflected (h : Conic p u v w) (g : Primitive u v w)
    (hM : Odd M) (hn : (M : ℤ) ∣ (p : ℤ) + 1) (hp : p % 32 = 3) :
    ∃ U V W : ℤ, Conic p U V W ∧ 32 ∣ U ∧ ¬ 8 ∣ W ∧
      IsCoprime (M : ℤ) W ∧ (M : ℤ) ∣ U^2 - 4*W^2 := by
  obtain ⟨r,s,hr,hF,hB,hr',hF',hB'⟩ := direction h g hM hn hp
  let F := r^2 + p*s^2-3
  let B := r*u+p*v*s-3*w
  refine ⟨_,_,_,conic_reflect h r s (F := F) (B := B) rfl rfl, ?_, ?_, ?_, ?_⟩
  · exact (dvd_mul_of_dvd_left hF' _).sub (dvd_mul_of_dvd_right hr' _)
  · have hw : (32 : ℤ) ∣ F*w := dvd_mul_of_dvd_left hF' _
    change ¬ (4 : ℤ) ∣ B at hB'
    omega
  · have h₂ : IsCoprime (M : ℤ) 2 := by
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr hM)
    refine coprime_mod ?_ ((h₂.mul_right hB).neg_right)
    rw [Int.modEq_iff_dvd]
    simpa [sub_eq_add_neg, B,F,add_assoc] using (dvd_mul_of_dvd_left hF w)
  have hf : F ≡ 0 [ZMOD (M : ℤ)] := Int.modEq_zero_iff_dvd.mpr hF
  have hu := ((hf.mul_right u).sub (Int.ModEq.refl (2*B*r))).pow 2
  have hw := ((hf.mul_right w).sub (Int.ModEq.refl (2*B))).pow 2
  rw [← Int.modEq_zero_iff_dvd]
  apply (hu.sub (hw.mul_left 4)).trans
  rw [Int.modEq_zero_iff_dvd]
  rw [show (0 * u - 2*B*r)^2 - 4 * (0*w-2*B)^2 = 4*B^2*(r^2-4) by ring]
  exact dvd_mul_of_dvd_right hr _

/-- A primitive solution with all the local normalizations. -/
theorem BasePrime.ready (h : BasePrime m p) (hm : Odd m) :
    ∃ r v w, Ready m p r v w := by
  obtain ⟨u,v,w,hc,g⟩ := h.initial
  have hM : Odd (15*m) := (by decide : Odd 15).mul hm
  obtain ⟨U,V,W,hC,hU,hW,hu,hr⟩ := reflected hc g hM h.neg h.mod32
  have hw : W ≠ 0 := by omega
  obtain ⟨d,x,y,z,rfl,rfl,rfl,hpr⟩ := primitive_triple U V W hw
  have h0 := hC.cancel (left_ne_zero_of_mul hw)
  have hco := h0.coprime hpr h.prime
  have hx8 : 8 ∣ x := drop_two (fun hd => hW (dvd_mul_of_dvd_left hd _)) hU
  have hz : Odd z := by
    rw [Int.odd_iff]
    by_contra he
    have hh : (2 : ℤ) ∣ z := by omega
    obtain ⟨a,b,heq⟩ := hco
    have hp : (2 : ℤ) ∣ a*x + b*z := (dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ x) _).add
      (dvd_mul_of_dvd_right hh _)
    omega
  obtain ⟨r,rfl⟩ := (show (4 : ℤ) ∣ x by omega)
  refine ⟨r,y,z,?_,by rw [Int.even_iff]; omega,hz,
    hco.of_isCoprime_of_dvd_left (dvd_mul_left _ _),
    hu.of_isCoprime_of_dvd_right (dvd_mul_left _ _),?_⟩
  · unfold Conic at h0
    linear_combination h0
  have h₂ : IsCoprime (↑(15*m : ℕ) : ℤ) 4 := by
    have H : (15*m).Coprime 4 := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hM)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr H
  have hd := hu.of_isCoprime_of_dvd_right (dvd_mul_right _ z)
  apply (hd.pow_right.mul_right h₂).dvd_of_dvd_mul_left (y := d^2 * 4)
  rw [show d^2 * 4 * (4*r^2-z^2) = (d*(4*r))^2-4*(d*z)^2 by ring]
  exact hr

theorem Ready.w_ne (h : Ready m p u v w) : w ≠ 0 := by
  have := Int.odd_iff.mp h.odd; omega

theorem Ready.v_odd (h : Ready m p u v w) : Odd v := by
  have he := h.eqn
  have hw := Int.odd_iff.mp (h.odd.pow (n := 2))
  have hp : Odd ((p : ℤ) * v^2) := Int.odd_iff.mpr (by omega)
  exact (Int.odd_pow.mp (Int.odd_mul.mp hp).2).resolve_right (by decide)

theorem Ready.v_ne (h : Ready m p u v w) : v ≠ 0 := by
  have := Int.odd_iff.mp h.v_odd; omega

theorem Ready.mod_m (h : Ready m p u v w) : (m : ℤ) ∣ 4*u^2 - w^2 := by
  exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) h.congr

theorem Ready.unit_m (h : Ready m p u v w) : IsCoprime (m : ℤ) w := by
  exact h.unit.of_isCoprime_of_dvd_left (by rw [Nat.cast_mul]; exact dvd_mul_left _ _)

theorem Ready.unit_p (h : Ready m p u v w) (hp : BasePrime m p) :
    IsCoprime (p : ℤ) w := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.prime.coprime_iff_not_dvd,
    ← Int.natCast_dvd]
  intro hw
  have hx : (p : ℤ) ∣ (4*u)^2 := by
    rw [show (4*u)^2 = 3*w^2-p*v^2 by linear_combination h.eqn]
    exact (dvd_mul_of_dvd_right (dvd_pow hw (by decide : 2 ≠ 0)) _).sub (dvd_mul_right _ _)
  have hc : IsCoprime (p : ℤ) 4 := by
    have H : p.Coprime 4 := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hp.odd)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr H
  have hu := hc.dvd_of_dvd_mul_left ((Nat.prime_iff_prime_int.mp hp.prime).dvd_of_dvd_pow hx)
  obtain ⟨a,b,he⟩ := h.cop
  have ht : (p : ℤ) ∣ 1 := he ▸ ((dvd_mul_of_dvd_right hu a).add (dvd_mul_of_dvd_right hw b))
  exact hp.prime.not_dvd_one (by exact_mod_cast ht)

end RationalPentagons
