import FourForms
import InducedCyclesApplications

/-!
# Reduction to a precise instance of the theorem on linear forms in primes

`FourPrimeForms` is an explicit premise. It is the four-form,
fixed-cone, single-point consequence of Theorem 1.1 in Harpaz, Skorobogatov
and Wittenberg (arXiv:1304.3333), whose input is Green, Tao and Ziegler.
All congruence and non-proportionality checks for its application are proved
in this file. The fixed open convex cone is 8y < x < 10y and (9,1) lies in it.
-/

open UnitDistanceSpace
namespace RationalPentagons

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ

def Form.atPoint (L : Form) (i j : ℤ) := L.a * i + L.b * j + L.c

def FourPrimeForms : Prop :=
  ∀ F : Fin 4 → Form,
    (∀ i j, i ≠ j → (F i).a * (F j).b ≠ (F j).a * (F i).b) →
    (∀ p : ℕ, p.Prime → ∃ x y : ℤ, ∀ i, ¬ (p : ℤ) ∣ (F i).atPoint x y) →
    (∀ i, 0 < (F i).a * 9 + (F i).b) →
    ∃ x y : ℤ, 8 * y < x ∧ x < 10 * y ∧
      ∀ i, ∃ p : ℕ, p.Prime ∧ (p : ℤ) = (F i).atPoint x y

def forms (M Z Y : ℤ) : Fin 4 → Form :=
  ![⟨3 * M, -2 * M, 3 * Z - 2 * Y⟩,
    ⟨M, 2 * M, Z + 2 * Y⟩, ⟨M, M, Z + Y⟩, ⟨M, -M, Z - Y⟩]

theorem positive_forms {M : ℤ} (h : 0 < M) (Z Y : ℤ) (i : Fin 4) :
    0 < (forms M Z Y i).a * 9 + (forms M Z Y i).b := by
  fin_cases i <;> simp [forms] <;> omega

theorem independent_forms {M : ℤ} (h : 0 < M) (Z Y : ℤ) (i j : Fin 4) (hne : i ≠ j) :
    (forms M Z Y i).a * (forms M Z Y j).b ≠
    (forms M Z Y j).a * (forms M Z Y i).b := by
  have hsq : 0 < M ^ 2 := by positivity
  fin_cases i <;> fin_cases j <;> simp [forms, h.ne'] at hne ⊢ <;> nlinarith

theorem small_crt {m : ℕ} (hm : Odd m) (a b : ℤ) :
    ∃ z : ℤ, 0 ≤ z ∧ z < 8 * m ∧ 8 ∣ z - a ∧ (m : ℤ) ∣ z - b := by
  have h2 : IsCoprime (2 : ℤ) m := by
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hm)
  have h8 : IsCoprime (8 : ℤ) m := by simpa using h2.pow_left (m := 3)
  obtain ⟨z, ha, hb⟩ := crtZ h8 a b
  have hp : 0 < 8 * (m : ℤ) := by have := hm.pos; positivity
  refine ⟨z % (8 * m), Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp, ?_, ?_⟩
  have h := (Int.mod_modEq z (8 * m)).symm
  · exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr ha).trans (h.of_dvd (dvd_mul_right _ _)))
  exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr hb).trans
    ((Int.mod_modEq z (8 * m)).symm.of_dvd (dvd_mul_left _ _)))

/-- Choose residues in the fundamental box so that the fixed cone always suffices. -/
theorem residues {m : ℕ} (hm : Odd m) :
    ∃ Z Y : ℤ, 0 ≤ Z ∧ Z < 8 * m ∧ 0 ≤ Y ∧ Y < 8 * m ∧
      8 ∣ Z - 1 ∧ 8 ∣ Y - (1 - m) ∧ (m : ℤ) ∣ Z ∧ (m : ℤ) ∣ 2 * Y + 1 := by
  obtain ⟨Z,hZ,hz,za,zb⟩ := small_crt hm 1 0
  obtain ⟨Y,hY,hy,ya,yb⟩ := small_crt hm (1 - m) ((m : ℤ) / 2)
  refine ⟨Z,Y,hZ,hz,hY,hy,za,ya,by simpa using zb,?_⟩
  obtain ⟨w, hw⟩ := yb
  have h := Nat.odd_iff.mp hm
  exact ⟨2 * w + 1, by rw [mul_add, ← mul_assoc, mul_comm (m : ℤ), mul_assoc]; omega⟩

theorem admissible_at_two {m : ℕ} (hm : Odd m) {Z Y : ℤ} (hz : 8 ∣ Z - 1)
    (hy : 8 ∣ Y - (1 - m)) (i : Fin 4) :
    ¬ (2 : ℤ) ∣ (forms (8 * m) Z Y i).atPoint 0 0 := by
  have h := Nat.odd_iff.mp hm
  fin_cases i <;> simp [forms, Form.atPoint] <;> omega

theorem admissible_at_divisor {p Z Y : ℤ} (hp : Prime p) (hz : p ∣ Z)
    (hy : p ∣ 2 * Y + 1) (M : ℤ) (i : Fin 4) :
    ¬ p ∣ (forms M Z Y i).atPoint 0 0 := by
  obtain ⟨k, hk⟩ := hz
  obtain ⟨l, hl⟩ := hy
  rintro ⟨u, hu⟩
  apply hp.not_dvd_one
  fin_cases i <;> simp [forms, Form.atPoint] at hu
  · exact ⟨u - 3 * k + l, by linear_combination hu - 3 * hk + hl⟩
  · exact ⟨-u + k + l, by linear_combination -hu + hk + hl⟩
  · exact ⟨-2 * u + 2 * k + l, by linear_combination -2 * hu + 2 * hk + hl⟩
  · exact ⟨2 * u - 2 * k + l, by linear_combination 2 * hu - 2 * hk + hl⟩

/-- For every other prime we can prescribe (Z,Y) = (0,1) modulo p. -/
theorem admissible_elsewhere {p M : ℤ} (h : IsCoprime p M) (h2 : ¬ p ∣ 2)
    (Z Y : ℤ) : ∃ x y : ℤ, ∀ i, ¬ p ∣ (forms M Z Y i).atPoint x y := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨-b * Z,b * (1 - Y),?_⟩
  rintro i ⟨u,hu⟩
  apply h2
  fin_cases i <;> simp [forms, Form.atPoint] at hu
  · exact ⟨-u + a * (2 + 3 * Z - 2 * Y), by
      linear_combination -hu - (2 + 3 * Z - 2 * Y) * hab⟩
  · exact ⟨u + a * (2 - Z - 2 * Y), by
      linear_combination hu - (2 - Z - 2 * Y) * hab⟩
  · exact ⟨2 * (u + a * (1 - Z - Y)), by
      linear_combination 2 * hu - 2 * (1 - Z - Y) * hab⟩
  · exact ⟨2 * (-u + a * (1 + Z - Y)), by
      linear_combination -2 * hu - 2 * (1 + Z - Y) * hab⟩

theorem admissible {m : ℕ} (hm : Odd m) {Z Y : ℤ} (hz : 8 ∣ Z - 1)
    (hy : 8 ∣ Y - (1 - m)) (hz' : (m : ℤ) ∣ Z) (hy' : (m : ℤ) ∣ 2 * Y + 1)
    (p : ℕ) (hp : p.Prime) :
    ∃ x y : ℤ, ∀ i, ¬ (p : ℤ) ∣ (forms (8 * m) Z Y i).atPoint x y := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  by_cases h : p = 2
  · subst p
    exact ⟨0,0,by simpa using admissible_at_two hm hz hy⟩
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    exact_mod_cast (show ¬ p ∣ 2 from fun h' => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'))
  by_cases h' : (p : ℤ) ∣ m
  · exact ⟨0,0,admissible_at_divisor hp' (h'.trans hz') (h'.trans hy') _⟩
  apply admissible_elsewhere _ h2
  have hc : IsCoprime (p : ℤ) 2 := hp'.irreducible.coprime_iff_not_dvd.mpr h2
  exact IsCoprime.mul_right (by simpa using hc.pow_right (n := 3))
    (hp'.irreducible.coprime_iff_not_dvd.mpr h')

/-- Verification of every hypothesis required by the prime-pattern input. -/
theorem pattern_of_prime_forms (primes : FourPrimeForms) {m : ℕ} (hm : Odd m) :
    Nonempty (Pattern m) := by
  obtain ⟨Z,Y,hZ,hz,hY,hy,za,ya,zb,yb⟩ := residues hm
  have hM : 0 < 8 * (m : ℤ) := by omega
  obtain ⟨x,y,hx,hy',values⟩ := primes _ (independent_forms hM Z Y)
    (admissible hm za ya zb yb) (positive_forms hM Z Y)
  obtain ⟨A,p,a⟩ := values 0
  obtain ⟨B,q,b⟩ := values 1
  obtain ⟨C,r,c⟩ := values 2
  obtain ⟨D,s,d⟩ := values 3
  simp [forms, Form.atPoint] at a b c d
  have ypos : 0 < y := by omega
  have hcone : 4 * (Y + 8 * m * y) < Z + 8 * m * x := by
    nlinarith [mul_lt_mul_of_pos_left hx hM,
      mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) hM.le]
  refine ⟨⟨Z + 8 * m * x, Y + 8 * m * y, A, B, C, D, by positivity, hcone,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p, q, r, s⟩⟩
  · obtain ⟨k, hk⟩ := za
    exact ⟨k + m * x, by linear_combination hk⟩
  · obtain ⟨k, hk⟩ := ya
    exact ⟨k + m * y, by linear_combination hk⟩
  · obtain ⟨k, hk⟩ := zb
    exact ⟨k + 8 * x, by linear_combination hk⟩
  · obtain ⟨k, hk⟩ := yb
    exact ⟨k + 16 * y, by linear_combination hk⟩
  · linear_combination a
  · linear_combination b
  · linear_combination c
  · linear_combination d

theorem positive_projections_of_prime_forms (primes : FourPrimeForms)
    {m : ℕ} (hm : Odd m) :
    ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x + y = 1 / 2 ∧ Projections (2 * m) x y := by
  obtain ⟨P⟩ := pattern_of_prime_forms primes hm
  exact positive_projections hm P

/-- Joe and Noble, Questions 2 and 3. The displayed prime-configuration
principle is the only external theorem used as a hypothesis. -/
theorem symmetric_of_prime_forms (primes : FourPrimeForms) {m : ℕ} (hm : Odd m) :
    SymmetricFive (2 * m) := by
  obtain ⟨x,y,hx,hy,hxy,h⟩ := positive_projections_of_prime_forms primes hm
  exact symmetric_of_projections (by have := hm.pos; positivity) hx hy hxy h

/-- Alternative route to Conjecture 2 via four simultaneous prime values.
The unconditional proof in RationalPentagonTheorem does not import this file. -/
theorem bjn_of_prime_forms (primes : FourPrimeForms) {t : ℕ} (ht : InT t) :
    oddGirth (graph t) = 5 := by
  have ht' := ht.1
  have hm : Odd (t / 2) := by rw [Nat.odd_iff]; omega
  apply oddGirth_eq_five _ (triangle_free ht)
  apply girth_le_of_symmetric
  simpa only [show 2 * (t / 2) = t by omega] using symmetric_of_prime_forms primes hm

end RationalPentagons

open RationalPentagons
namespace InducedCycles

/-- The same for all of `InT`, conditional on the prime-value principle. -/
theorem lengths_of_prime_forms (primes : FourPrimeForms) {t n : ℕ} (ht : InT t) :
    HasInducedCycle (graph t) n ↔ 4 ≤ n :=
  lengths_of_oddGirth_five (bjn_of_prime_forms primes ht)

end InducedCycles
