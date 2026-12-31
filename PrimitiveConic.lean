import RationalFrames

/-!
# A primitive point with controlled residues

An integral representation of three by X²+pY² is adjusted by one
reflection. We work with integer triples so that division by common
factors can be carried out before reducing the coordinates.
-/

open UnitDistanceSpace
namespace RationalPentagons

variable {m p : ℕ}

def Conic (p : ℕ) (u v w : ℤ) : Prop :=
  u ^ 2 + (p : ℤ) * v ^ 2 = 3 * w ^ 2

def Primitive (u v w : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → (q : ℤ) ∣ u → (q : ℤ) ∣ v → (q : ℤ) ∣ w → False

theorem primitive_triple (u v w : ℤ) (hw : w ≠ 0) :
    ∃ d r s z : ℤ, u = d*r ∧ v = d*s ∧ w = d*z ∧ Primitive r s z := by
  induction h : w.natAbs using Nat.strong_induction_on generalizing u v w with
  | h n ih =>
    by_cases H : Primitive u v w
    · exact ⟨1,u,v,w,by simp,by simp,by simp,H⟩
    unfold Primitive at H
    push Not at H
    obtain ⟨q,hq,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,-⟩ := H
    have hc : c ≠ 0 := right_ne_zero_of_mul hw
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    have hl : c.natAbs < n := by
      rw [← h]
      simpa using (Nat.mul_lt_mul_right (Int.natAbs_pos.mpr hc)).mpr hq.one_lt
    obtain ⟨d,r,s,z,hr,hs,hz,hP⟩ := ih _ hl a b c hc rfl
    exact ⟨q*d,r,s,z,by rw [hr,mul_assoc],by rw [hs,mul_assoc],by rw [hz,mul_assoc],hP⟩

theorem Conic.cancel {d u v w : ℤ} (h : Conic p (d*u) (d*v) (d*w)) (hd : d ≠ 0) :
    Conic p u v w := by
  unfold Conic at *
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination h

theorem BasePrime.initial (h : BasePrime m p) :
    ∃ u v w : ℤ, Conic p u v w ∧ Primitive u v w := by
  obtain ⟨r, hr⟩ := exists_sqrt h.prime h.jac_three
  have ht : (3 : ℤ) ∣ (p : ℤ) + 1 := dvd_trans (by push_cast; exact ⟨5 * m, by ring⟩) h.neg
  obtain ⟨k,hk⟩ := ht
  have hc : IsCoprime (p : ℤ) 3 := ⟨-1,k,by linear_combination -hk⟩
  obtain ⟨v,u,w,hne,he⟩ := legendre_conic (a := p) (b := 1) (c := 3) h.prime.pos
    one_pos (by decide) (by rw [Nat.cast_one]; exact isCoprime_one_right)
    (by simpa using hc) (by rw [Nat.cast_one]; exact isCoprime_one_left)
    (fun g => h.nonsq (by simpa using g.1)) r 0 1
    (by simpa using hr) (by simp) (by simp [hk])
  have hw : w ≠ 0 := by
    rintro rfl
    norm_num at he
    have := h.prime.pos
    rcases hne with hv | hu | h0 <;> first | exact h0 rfl | exact (ne_of_gt (by positivity)) he
  obtain ⟨d,r,s,z,rfl,rfl,rfl,hP⟩ := primitive_triple u v w hw
  refine ⟨r,s,z, ?_,hP⟩
  refine Conic.cancel ?_ (left_ne_zero_of_mul hw)
  simpa [Conic,add_comm] using he

/-- A prime coefficient can absorb at most one copy of q. -/
theorem prime_square_cancel {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {z : ℤ} (h : (q : ℤ) ^ 2 ∣ p * z ^ 2) : (q : ℤ) ∣ z := by
  have hq' := Nat.prime_iff_prime_int.mp hq
  apply hq'.dvd_of_dvd_pow (n := 2)
  by_cases he : q = p
  · subst p
    rw [pow_two] at h
    exact (mul_dvd_mul_iff_left hq'.ne_zero).mp h
  have hn : ¬ (q : ℤ) ∣ (p : ℤ) := by
    rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hq hp]
    exact he
  exact (hq'.dvd_or_dvd (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h)).resolve_left hn

variable {u v w : ℤ}

theorem Conic.no_both (h : Conic p u v w) (g : Primitive u v w)
    {q : ℕ} (hq : q.Prime) (hu : (q : ℤ) ∣ u) (hv : (q : ℤ) ∣ v) : False := by
  apply g q hq hu hv
  apply prime_square_cancel Nat.prime_three hq
  simpa only [Nat.cast_ofNat, ← (show u^2 + (p : ℤ)*v^2 = 3*w^2 from h)] using
    (pow_dvd_pow_of_dvd hu 2).add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv 2) (p : ℤ))

theorem Conic.coprime (h : Conic p u v w) (g : Primitive u v w)
    (hp : p.Prime) : IsCoprime u w := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro q hq hu hw
  apply g q hq (Int.natCast_dvd.mpr hu) _ (Int.natCast_dvd.mpr hw)
  apply prime_square_cancel hp hq
  have H := (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hw) 2) 3).sub
    (pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hu) 2)
  unfold Conic at h
  rwa [← h,add_sub_cancel_left] at H

/-- A positive idempotent power in a finite monoid. -/
theorem idem_pow {M : Type*} [Monoid M] [Finite M] (a : M) :
    ∃ k : ℕ, 0 < k ∧ (a ^ k) ^ 2 = a ^ k := by
  have hp : ∃ i j : ℕ, i < j ∧ a ^ i = a ^ j := by
    obtain ⟨i,j,h,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
    rcases lt_or_gt_of_ne h with l | l
    · exact ⟨i,j,l,he⟩
    exact ⟨j,i,l,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := hp
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hd : 0 < d := by omega
  rw [pow_add] at he
  have hr (r : ℕ) : a ^ i * (a ^ d) ^ r = a ^ i := by
    induction r with
    | zero => simp
    | succ r ih => simp only [pow_succ, ← mul_assoc, ih, ← he]
  let k := d * (i+1)
  have hki : i ≤ k := by unfold k; nlinarith
  refine ⟨k,by unfold k; positivity,?_⟩
  have h : a ^ i * a ^ k = a ^ i := by unfold k; rw [pow_mul]; exact hr _
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le' hki
  rw [pow_two, show a ^ k = a ^ z * a ^ i by rw [← pow_add, ← hz], mul_assoc,
    show a ^ i * (a ^ z * a ^ i) = a ^ i by rw [← pow_add, ← hz,h]]

theorem idem_int {M : ℕ} (hM : 0 < M) (b : ℤ) :
    ∃ k : ℕ, 0 < k ∧ (M : ℤ) ∣ (b ^ k) ^ 2 - b ^ k := by
  have := NeZero.of_pos hM
  obtain ⟨k,hk,h⟩ := idem_pow (b : ZMod M)
  refine ⟨k,hk,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rw [h,sub_self]

/-- The two sign choices cannot both give a tangent direction. -/
theorem nontangent {M q : ℕ} (h : Conic p u v w) (g : Primitive u v w)
    (hM : Odd M) (hn : (M : ℤ) ∣ (p : ℤ) + 1)
    (hq : q.Prime) (hd : q ∣ M)
    (hp : (q : ℤ) ∣ 2*u-v-3*w) (hm : (q : ℤ) ∣ -2*u-v-3*w) : False := by
  have hq' := Nat.prime_iff_prime_int.mp hq
  have hn' : (q : ℤ) ∣ (p : ℤ) + 1 := dvd_trans (Int.natCast_dvd_natCast.mpr hd) hn
  have h4 : IsCoprime (q : ℤ) 4 := by
    have H : M.Coprime 4 := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hM)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr (H.of_dvd_left hd)
  have hu : (q : ℤ) ∣ u := h4.dvd_of_dvd_mul_left (by convert hp.sub hm using 1; ring)
  apply h.no_both g hq hu
  have hv : (q : ℤ) ∣ v + 3*w := by
    rw [show v + 3*w = 2*u - (2*u-v-3*w) by ring]
    exact (dvd_mul_of_dvd_right hu 2).sub hp
  apply hq'.dvd_of_dvd_pow (n := 2)
  apply h4.dvd_of_dvd_mul_left
  unfold Conic at h
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hk⟩ := hn'
  refine ⟨j*(v-3*w)+3*(i*u+k*v^2), ?_⟩
  linear_combination (v-3*w)*hj + 3*u*hi + 3*v^2*hk - 3*h

/-- Choose one of the two signs at each prime power of M simultaneously. -/
theorem good_sign {M : ℕ} (h : Conic p u v w) (g : Primitive u v w)
    (hM : Odd M) (hn : (M : ℤ) ∣ (p : ℤ) + 1) :
    ∃ r : ℤ, (M : ℤ) ∣ r^2-4 ∧ IsCoprime (M : ℤ) (r*u-v-3*w) := by
  obtain ⟨k,hk,hE⟩ := idem_int hM.pos (2*u-v-3*w)
  let E := (2*u-v-3*w)^k
  change (M : ℤ) ∣ E^2-E at hE
  refine ⟨4*E-2, ?_, ?_⟩
  · rw [show (4*E-2)^2-4 = 16*(E^2-E) by ring]
    exact dvd_mul_of_dvd_right hE 16
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro q hq hd he
  have hd' := Int.natCast_dvd_natCast.mpr hd
  have h' := Int.natCast_dvd.mpr he
  have hq' := Nat.prime_iff_prime_int.mp hq
  have H : (q : ℤ) ∣ E * (E-1) := by
    rw [show E * (E-1) = E^2-E by ring]
    exact dvd_trans hd' hE
  have hb : (q : ℤ) ∣ 2*u-v-3*w := by
    rcases hq'.dvd_or_dvd H with h₀ | h₁
    · exact hq'.dvd_of_dvd_pow (n := k) h₀
    rw [show 2*u-v-3*w = (4*E-2)*u-v-3*w - (E-1)*(4*u) by ring]
    exact h'.sub (dvd_mul_of_dvd_left h₁ _)
  apply nontangent h g hM hn hq hd hb
  rw [show -2*u-v-3*w = (4*E-2)*u-v-3*w - E*(4*u) by ring]
  exact h'.sub (dvd_mul_of_dvd_left (dvd_pow hb hk.ne') _)

theorem sign_two (h : Conic p u v w) (g : Primitive u v w) (hp : Odd p) :
    ∃ s : ℤ, s^2 = 1 ∧ ¬ (4 : ℤ) ∣ p*v*s-3*w := by
  by_cases h1 : (4 : ℤ) ∣ p*v*1-3*w
  swap
  · exact ⟨1,by norm_num,h1⟩
  refine ⟨-1,by norm_num,?_⟩
  intro h2
  have hw : (2 : ℤ) ∣ w := by omega
  have hv : (2 : ℤ) ∣ v := by
    have hc : IsCoprime 2 (p : ℤ) := by
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hp)
    exact hc.dvd_of_dvd_mul_left (by omega)
  apply h.no_both g Nat.prime_two _ (by simpa using hv)
  apply (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (n:=2)
  unfold Conic at h
  rw [Nat.cast_ofNat, show u^2 = 3*w^2-p*v^2 by linarith]
  exact (dvd_mul_of_dvd_right (dvd_pow hw (by decide : 2 ≠ 0)) _).sub
    (dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2 ≠ 0)) _)

theorem coprime_mod {d x y : ℤ} (h : x ≡ y [ZMOD d]) (hx : IsCoprime d x) :
    IsCoprime d y := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  obtain ⟨a,b,he⟩ := hx
  exact ⟨a-k*b,b,by linear_combination he + b*hk⟩

/-- Choose a direction with the required unit conditions at all primes
of 15m and with bounded common powers of two. -/
theorem direction {M : ℕ} (h : Conic p u v w) (g : Primitive u v w) (hM : Odd M)
    (hn : (M : ℤ) ∣ (p : ℤ) + 1) (hp : p % 32 = 3) :
    ∃ r s : ℤ, (M : ℤ) ∣ r^2 - 4 ∧ (M : ℤ) ∣ r^2 + p*s^2 - 3 ∧
      IsCoprime (M : ℤ) (r*u+p*v*s-3*w) ∧ 32 ∣ r ∧ 32 ∣ r^2 + p*s^2 - 3 ∧
      ¬ (4 : ℤ) ∣ r*u+p*v*s-3*w := by
  obtain ⟨a,ha,ha'⟩ := good_sign h g hM hn
  obtain ⟨b,hb,hb'⟩ := sign_two h g (by rw [Nat.odd_iff]; omega)
  have hc : IsCoprime (M : ℤ) 32 := by
    have H : M.Coprime 32 := Nat.Coprime.pow_right 5 (Nat.coprime_two_right.mpr hM)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr H
  obtain ⟨r,hr,hr'⟩ := crtZ hc a 0
  obtain ⟨s,hs,hs'⟩ := crtZ hc 1 b
  rw [sub_zero] at hr'
  have hR : (M : ℤ) ∣ r^2 - 4 := Int.modEq_iff_dvd.mp
    ((Int.modEq_iff_dvd.mpr ha).trans ((Int.modEq_iff_dvd.mpr hr).pow 2))
  refine ⟨r,s,hR,?_,?_,hr',?_,?_⟩
  · have hS : (M : ℤ) ∣ s^2-1 := by
      simpa using Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr hs).pow 2)
    rw [show r^2 + p*s^2 - 3 = r^2-4 + p*(s^2-1) + (p+1) by ring]
    exact (hR.add (dvd_mul_of_dvd_right hS _)).add hn
  · refine coprime_mod ?_ ha'
    rw [Int.modEq_iff_dvd]
    rw [show r*u + p*v*s - 3*w - (a*u-v-3*w) =
      (r-a)*u + (p+1)*v*s - (s-1)*v by ring]
    exact ((dvd_mul_of_dvd_left hr _).add (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hn _) _)).sub (dvd_mul_of_dvd_left hs _)
  · have hS : (32 : ℤ) ∣ s^2-1 := by
      simpa only [hb] using Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr hs').pow 2)
    rw [show r^2 + p*s^2 - 3 = r^2 + p*(s^2-1) + (p-3 : ℤ) by ring]
    exact ((dvd_pow hr' (by decide : 2 ≠ 0)).add (dvd_mul_of_dvd_right hS _)).add (by omega)
  intro he
  have hu : (32 : ℤ) ∣ r*u + (p : ℤ)*v*(s-b) :=
    (dvd_mul_of_dvd_left hr' _).add (dvd_mul_of_dvd_right hs' _)
  apply hb'
  rw [show (p : ℤ)*v*b-3*w = r*u+p*v*s-3*w - (r*u+p*v*(s-b)) by ring]
  exact he.sub (dvd_trans (by decide : (4 : ℤ) ∣ 32) hu)

end RationalPentagons
