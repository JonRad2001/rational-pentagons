import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.FieldTheory.Extension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two-colouring the unit distance graph of `K ^ 3` over a number field `K`

Main result (`UnitDistanceSpace.main_tfae`): for a number field `K` the following are equivalent.

1. The points of `K ^ 3` can be coloured with two colours so that points at distance one always
   get different colours.
2. Some prime ideal of the ring of integers above `2` has odd local degree `e * f`.
3. For some `N`, `-1` is not a sum of two squares modulo `2 ^ N` in the ring of integers.

Initiator and project owner: Jonathan Radeck. Mathematics, formalisation and text: Claude
(Anthropic, Claude Opus 5.6). Not reviewed by a mathematician. No claim of priority is made.
-/

namespace UnitDistanceSpace

/-- The unit distance graph on `K^n`: `p` and `q` are adjacent when
`(p 0 - q 0) ^ 2 + ... + (p (n-1) - q (n-1)) ^ 2 = 1`. -/
def unitDistGraph (K : Type*) [Field K] (n : ℕ) : SimpleGraph (Fin n → K) where
  Adj p q := ∑ i, (p i - q i) ^ 2 = 1
  symm := ⟨fun p q h => by
    rw [← h]; exact Finset.sum_congr rfl fun i _ => by ring⟩
  loopless := ⟨fun p h => by simp at h⟩

end UnitDistanceSpace

namespace UnitDistanceSpace

section Valuation

variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem core (v : Valuation K Γ) (h2 : v 2 < 1) (hsq : ∀ x, v 2 ≠ v x ^ 2)
    (hω : ∀ x, v x ≤ 1 → v (x ^ 2 + x + 1) = 1) {b c t : K} (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t < 1) (h : 1 + b ^ 2 + c ^ 2 = t ^ 2) : False := by
  have h20 : v 2 ≠ 0 := fun h0 => hsq 0 (by simp [h0])
  have hbc : v (b * c) ≤ 1 := by rw [map_mul]; exact mul_le_one' hb hc
  have hq : v (b + c + b * c) ≤ 1 := v.map_add_le (v.map_add_le hb hc) hbc
  have hs : v (1 + b + c) ≤ 1 := v.map_add_le (v.map_add_le (by simp) hb) hc
  have key : ((1 + b + c) - t) * ((1 + b + c) + t) = 2 * (b + c + b * c) := by
    linear_combination h
  have hA : v ((1 + b + c) - t) ≤ 1 := v.map_sub_le hs ht.le
  have hB : v ((1 + b + c) + t) ≤ 1 := v.map_add_le hs ht.le
  have h2t : v (2 * t) < v 2 := by
    rw [map_mul]; exact mul_lt_of_lt_one_right (zero_lt_iff.mpr h20) ht
  rcases hq.lt_or_eq with hq1 | hq1
  · -- residue field contains a root of X^2 + X + 1
    have hs2 : v ((1 + b + c) ^ 2) < 1 := by
      have : (1 + b + c) ^ 2 = t * t + 2 * (b + c + b * c) := by linear_combination h
      rw [this]
      refine v.map_add_lt ?_ ?_
      · rw [map_mul]; exact mul_lt_one' ht ht
      · rw [map_mul]; exact mul_lt_one' h2 hq1
    have hs1 : v (1 + b + c) < 1 := by
      rw [map_pow] at hs2
      by_contra hcon
      exact absurd hs2 (not_lt.mpr (one_le_pow₀ (not_lt.mp hcon)))
    have h1 := hω b hb
    have h3 : b ^ 2 + b + 1 = (1 + b) * (1 + b + c) - (b + c + b * c) := by ring
    have h4 : v (b ^ 2 + b + 1) < 1 := by
      rw [h3]
      refine v.map_sub_lt ?_ hq1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (v.map_add_le (by simp) hb)) hs1
    exact absurd h1 h4.ne
  · have hAB : v ((1 + b + c) - t) * v ((1 + b + c) + t) = v 2 := by
      rw [← map_mul, key, map_mul, hq1, mul_one]
    have hA2 : v 2 ≤ v ((1 + b + c) - t) := by
      rw [← hAB]; exact mul_le_of_le_one_right' hB
    have hEq : v ((1 + b + c) + t) = v ((1 + b + c) - t) := by
      have : (1 + b + c) + t = ((1 + b + c) - t) + 2 * t := by ring
      rw [this]
      exact v.map_add_eq_of_lt_left (lt_of_lt_of_le h2t hA2)
    exact hsq ((1 + b + c) - t) (by rw [sq, ← hAB, hEq])

/-- If `a` has the largest valuation among the coordinates of a unit vector, it is integral. -/
theorem integral_of_max (v : Valuation K Γ) (h2 : v 2 < 1) (hsq : ∀ x, v 2 ≠ v x ^ 2)
    (hω : ∀ x, v x ≤ 1 → v (x ^ 2 + x + 1) = 1) {a b c : K} (hb : v b ≤ v a) (hc : v c ≤ v a)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : v a ≤ 1 := by
  by_contra hcon
  have ha1 : 1 < v a := not_le.mp hcon
  have hva : 0 < v a := lt_trans zero_lt_one ha1
  have ha : a ≠ 0 := fun h0 => by simp [h0] at hva
  refine core v h2 hsq hω (b := b / a) (c := c / a) (t := 1 / a) ?_ ?_ ?_ ?_
  · rw [map_div₀]; exact div_le_one_of_le₀ hb hva.le
  · rw [map_div₀]; exact div_le_one_of_le₀ hc hva.le
  · rw [map_div₀, map_one]; exact (div_lt_one₀ hva).mpr ha1
  · field_simp; linear_combination h

theorem unit_integral (v : Valuation K Γ) (h2 : v 2 < 1) (hsq : ∀ x, v 2 ≠ v x ^ 2)
    (hω : ∀ x, v x ≤ 1 → v (x ^ 2 + x + 1) = 1) {a b c : K}
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : v a ≤ 1 ∧ v b ≤ 1 ∧ v c ≤ 1 := by
  rcases le_total (v a) (v b) with hab | hab
  · rcases le_total (v b) (v c) with hbc | hbc
    · have := integral_of_max v h2 hsq hω (hab.trans hbc) hbc
        (show c ^ 2 + a ^ 2 + b ^ 2 = 1 by linear_combination h)
      exact ⟨(hab.trans hbc).trans this, hbc.trans this, this⟩
    · have := integral_of_max v h2 hsq hω hab hbc
        (show b ^ 2 + a ^ 2 + c ^ 2 = 1 by linear_combination h)
      exact ⟨hab.trans this, this, hbc.trans this⟩
  · rcases le_total (v a) (v c) with hac | hac
    · have := integral_of_max v h2 hsq hω hac (hab.trans hac)
        (show c ^ 2 + a ^ 2 + b ^ 2 = 1 by linear_combination h)
      exact ⟨hac.trans this, (hab.trans hac).trans this, this⟩
    · have := integral_of_max v h2 hsq hω hab hac h
      exact ⟨this, hab.trans this, hac.trans this⟩

theorem unit_sum (v : Valuation K Γ) (h2 : v 2 < 1) (hsq : ∀ x, v 2 ≠ v x ^ 2)
    (hω : ∀ x, v x ≤ 1 → v (x ^ 2 + x + 1) = 1) {a b c : K}
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : v (a + b + c - 1) < 1 := by
  obtain ⟨ha, hb, hc⟩ := unit_integral v h2 hsq hω h
  have hs : v (a + b + c) ≤ 1 := v.map_add_le (v.map_add_le ha hb) hc
  have hm : ∀ {x y : K}, v x ≤ 1 → v y ≤ 1 → v (x * y) ≤ 1 := fun hx hy => by
    rw [map_mul]; exact mul_le_one' hx hy
  have e : (a + b + c - 1) ^ 2 = 2 * (1 + (a * b + b * c + c * a) - (a + b + c)) := by
    linear_combination h
  have h3 : v ((a + b + c - 1) ^ 2) < 1 := by
    rw [e, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) h2
    exact v.map_sub_le (v.map_add_le (by simp)
      (v.map_add_le (v.map_add_le (hm ha hb) (hm hb hc)) (hm hc ha))) hs
  by_contra hcon
  rw [map_pow] at h3
  exact absurd h3 (not_lt.mpr (one_le_pow₀ (not_lt.mp hcon)))

/-- **Valuation criterion.** -/
theorem colorable_two_of_valuation (v : Valuation K Γ) (h2 : v 2 < 1) (hsq : ∀ x, v 2 ≠ v x ^ 2)
    (hω : ∀ x, v x ≤ 1 → v (x ^ 2 + x + 1) = 1) : (unitDistGraph K 3).Colorable 2 := by
  classical
  let V := v.valuationSubring
  let k := IsLocalRing.ResidueField V
  have mem : ∀ {x : K}, x ∈ V ↔ v x ≤ 1 := fun {x} => Valuation.mem_valuationSubring_iff v x
  have res0 : ∀ x : V, v (x : K) < 1 → IsLocalRing.residue V x = 0 := by
    intro x hx
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h1 : v (x : K) * v (y : K) = 1 := by
      rw [← map_mul]
      have : ((x * y : V) : K) = 1 := by rw [hy]; rfl
      rw [← map_one v, ← this]; rfl
    have h4 : v (y : K) ≤ 1 := mem.mp y.2
    exact absurd h1 (lt_of_le_of_lt (mul_le_of_le_one_right' h4) hx).ne
  have two0 : (2 : k) = 0 := by
    have h3 := res0 (2 : V) (by
      have h4 : ((2 : V) : K) = 2 := rfl
      rw [h4]; exact h2)
    rwa [map_ofNat] at h3
  have : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two0
  let _ : Algebra (ZMod 2) k := ZMod.algebra k 2
  obtain ⟨g, hg⟩ : ∃ g : k →ₗ[ZMod 2] ZMod 2, g 1 = 1 := by
    have hinj : LinearMap.ker (LinearMap.toSpanSingleton (ZMod 2) k 1) = ⊥ :=
      LinearMap.ker_toSpanSingleton _ one_ne_zero
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
    refine ⟨g, ?_⟩
    have := LinearMap.congr_fun hg 1
    simpa using this
  let A : AddSubgroup K := V.toSubring.toAddSubgroup
  let ρ : K → K := fun x => Quotient.out (QuotientAddGroup.mk x : K ⧸ A)
  have hρ : ∀ x, x - ρ x ∈ V := by
    intro x
    have h1 : (QuotientAddGroup.mk (ρ x) : K ⧸ A) = QuotientAddGroup.mk x := Quotient.out_eq _
    have h5 := QuotientAddGroup.eq.mp h1
    have h6 : -ρ x + x ∈ V := h5
    rwa [neg_add_eq_sub] at h6
  have hρe : ∀ x y, x - y ∈ V → ρ x = ρ y := by
    intro x y hxy
    have : (QuotientAddGroup.mk y : K ⧸ A) = QuotientAddGroup.mk x := by
      rw [QuotientAddGroup.eq]
      change -y + x ∈ V
      rwa [neg_add_eq_sub]
    simp only [ρ, this]
  let c : (Fin 3 → K) → ZMod 2 := fun p =>
    g (IsLocalRing.residue V (∑ i, ⟨p i - ρ (p i), hρ (p i)⟩))
  have C : (unitDistGraph K 3).Coloring (ZMod 2) := by
    refine SimpleGraph.Coloring.mk c ?_
    intro p q hpq heq
    have h' : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = 1 := by
      have h7 : ∑ i, (p i - q i) ^ 2 = 1 := hpq
      rwa [Fin.sum_univ_three] at h7
    obtain ⟨h_0, h_1, h_2⟩ := unit_integral v h2 hsq hω h'
    have hs := unit_sum v h2 hsq hω h'
    have hi : ∀ i, p i - q i ∈ V := by
      intro i; fin_cases i
      exacts [mem.mpr h_0, mem.mpr h_1, mem.mpr h_2]
    have hd : (∑ i, (⟨p i - ρ (p i), hρ (p i)⟩ : V)) - ∑ i, (⟨q i - ρ (q i), hρ (q i)⟩ : V) - 1
        = ⟨p 0 - q 0, hi 0⟩ + ⟨p 1 - q 1, hi 1⟩ + ⟨p 2 - q 2, hi 2⟩ - 1 := by
      apply Subtype.ext
      simp only [Fin.sum_univ_three]
      push_cast
      rw [hρe _ _ (hi 0), hρe _ _ (hi 1), hρe _ _ (hi 2)]
      ring
    have h8 := res0 (⟨p 0 - q 0, hi 0⟩ + ⟨p 1 - q 1, hi 1⟩ + ⟨p 2 - q 2, hi 2⟩ - 1) (by
      push_cast; exact hs)
    rw [← hd, map_sub, map_sub, map_one, sub_eq_zero] at h8
    have h9 : c p - c q = 1 := by
      simp only [c]
      rw [← map_sub, h8, hg]
    rw [heq, sub_self] at h9
    exact zero_ne_one h9
  simpa using C.colorable

end Valuation
end UnitDistanceSpace

namespace UnitDistanceSpace

section Parity

variable {K : Type*} [Field K]

/-- `EvenSum x`: the vector `x` is a sum of an even number of unit vectors of `K^3`. -/
inductive EvenSum : (Fin 3 → K) → Prop
  | zero : EvenSum 0
  | step {x u w : Fin 3 → K} : EvenSum x → ∑ i, u i ^ 2 = 1 → ∑ i, w i ^ 2 = 1 →
      EvenSum (x + u + w)

theorem EvenSum.add {x y : Fin 3 → K} (hx : EvenSum x) (hy : EvenSum y) : EvenSum (x + y) := by
  induction hy with
  | zero => simpa using hx
  | step _ hu hw ih =>
    have := EvenSum.step ih hu hw
    convert this using 1
    abel

theorem EvenSum.neg {x : Fin 3 → K} (hx : EvenSum x) : EvenSum (-x) := by
  induction hx with
  | zero => simpa using EvenSum.zero
  | @step x u w _ hu hw ih =>
    have := EvenSum.step (u := -u) (w := -w) ih (by simpa using hu) (by simpa using hw)
    convert this using 1
    abel

theorem EvenSum.pair {u w : Fin 3 → K} (hu : ∑ i, u i ^ 2 = 1) (hw : ∑ i, w i ^ 2 = 1) :
    EvenSum (u + w) := by
  simpa using EvenSum.step EvenSum.zero hu hw

/-- In a two-colouring, points that differ by an even sum of unit vectors have the same colour. -/
theorem color_eq_of_evenSum (C : (unitDistGraph K 3).Coloring (Fin 2)) {x : Fin 3 → K}
    (hx : EvenSum x) : ∀ p, C (p + x) = C p := by
  induction hx with
  | zero => intro p; simp
  | @step x u w _ hu hw ih =>
    intro p
    have h1 : C (p + x + u) ≠ C (p + x) := C.valid (by
      change ∑ i, ((p + x + u) i - (p + x) i) ^ 2 = 1
      simpa using hu)
    have h2 : C (p + x + u + w) ≠ C (p + x + u) := C.valid (by
      change ∑ i, ((p + x + u + w) i - (p + x + u) i) ^ 2 = 1
      simpa using hw)
    have e : p + (x + u + w) = p + x + u + w := by abel
    rw [e, ← ih p]
    omega

/-- projection-type map: `u ↦ 2 (u·w)/(w·w) w` turns even sums into even sums -/
theorem EvenSum.proj {x : Fin 3 → K} (hx : EvenSum x) (w : Fin 3 → K)
    (hw : ∑ i, w i ^ 2 ≠ 0) :
    EvenSum (fun j => 2 * (∑ i, x i * w i) / (∑ i, w i ^ 2) * w j) := by
  induction hx with
  | zero => convert EvenSum.zero using 1; funext j; simp
  | @step x u y _ hu hy ih =>
    have key : ∀ u : Fin 3 → K, ∑ i, u i ^ 2 = 1 →
        EvenSum (fun j => 2 * (∑ i, u i * w i) / (∑ i, w i ^ 2) * w j) := by
      intro u hu
      have h1 : ∑ j, (2 * (∑ i, u i * w i) / (∑ i, w i ^ 2) * w j - u j) ^ 2 = 1 := by
        simp only [Fin.sum_univ_three] at hu hw ⊢
        field_simp
        linear_combination (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ^ 2 * hu
      convert EvenSum.pair h1 hu using 1
      funext j; simp
    convert (ih.add (key u hu)).add (key y hy) using 1
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

def e₁ : Fin 3 → K := ![1, 0, 0]

/-- multiples of the first basis vector which are even sums -/
def E (K : Type*) [Field K] : AddSubgroup K where
  carrier := {r | EvenSum (r • (e₁ : Fin 3 → K))}
  zero_mem' := by simpa using EvenSum.zero
  add_mem' := fun ha hb => by
    simp only [Set.mem_ofPred_eq, add_smul] at *; exact ha.add hb
  neg_mem' := fun ha => by
    simp only [Set.mem_ofPred_eq, neg_smul] at *; exact ha.neg

theorem unit_e₁ : ∑ i, (e₁ : Fin 3 → K) i ^ 2 = 1 := by simp [e₁, Fin.sum_univ_three]

theorem two_mem_E : (2 : K) ∈ E K := by
  change EvenSum _
  have := EvenSum.pair (K := K) unit_e₁ unit_e₁
  rwa [← two_smul K] at this

/-- `E` is stable under multiplication by `4 / (1 + s ^ 2 + t ^ 2)` -/
theorem mul_mem_E {r : K} (hr : r ∈ E K) (s t : K) (h : 1 + s ^ 2 + t ^ 2 ≠ 0) :
    4 / (1 + s ^ 2 + t ^ 2) * r ∈ E K := by
  have h1 : EvenSum (r • (e₁ : Fin 3 → K)) := hr
  have h2 := (h1.proj ![1, s, t] (by simpa [Fin.sum_univ_three] using h)).proj e₁ (by
    rw [unit_e₁]; exact one_ne_zero)
  change EvenSum _
  convert h2 using 1
  funext j
  fin_cases j <;> simp [e₁, Fin.sum_univ_three]
  ring

theorem one_notMem_E (C : (unitDistGraph K 3).Coloring (Fin 2)) : (1 : K) ∉ E K := by
  intro h
  have h1 : EvenSum ((1 : K) • (e₁ : Fin 3 → K)) := h
  have h2 := color_eq_of_evenSum C h1 0
  refine C.valid (v := 0 + (1 : K) • (e₁ : Fin 3 → K)) (w := 0) ?_ h2
  change ∑ i, ((0 + (1 : K) • (e₁ : Fin 3 → K)) i - (0 : Fin 3 → K) i) ^ 2 = 1
  simpa using unit_e₁

end Parity
end UnitDistanceSpace

namespace UnitDistanceSpace

section Local

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Orders of vanishing at a prime ideal add up. -/
theorem mul_notMem_pow (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥) {i j : ℕ} {x y : R}
    (hx : x ∉ P ^ (i + 1)) (hy : y ∉ P ^ (j + 1)) : x * y ∉ P ^ (i + j + 1) := by
  let w : IsDedekindDomain.HeightOneSpectrum R := ⟨P, inferInstance, hP⟩
  have hx0 : w.intValuation x ≠ 0 := by
    apply w.intValuation_ne_zero; rintro rfl; exact hx (Ideal.zero_mem _)
  have hy0 : w.intValuation y ≠ 0 := by
    apply w.intValuation_ne_zero; rintro rfl; exact hy (Ideal.zero_mem _)
  have h1 := (w.intValuation_le_pow_iff_mem x (i + 1)).not.mpr hx
  have h2 := (w.intValuation_le_pow_iff_mem y (j + 1)).not.mpr hy
  refine (w.intValuation_le_pow_iff_mem (x * y) (i + j + 1)).not.mp ?_
  rw [map_mul]
  rw [← WithZero.exp_log hx0, ← WithZero.exp_log hy0] at *
  rw [← WithZero.exp_add]
  rw [WithZero.exp_le_exp] at *
  push_cast at *
  omega

/-- Dyadic prime with even ramification index: `-1` is a sum of two squares modulo every power. -/
theorem sum_two_sq_of_even_ramification (P : Ideal R) [P.IsMaximal] (hP : P ≠ ⊥) [Finite (R ⧸ P)]
    (m : ℕ) (hm : 1 ≤ m) (h2 : (2 : R) ∈ P ^ (2 * m)) (h2' : (2 : R) ∉ P ^ (2 * m + 1)) (M : ℕ) :
    ∃ a b : R, a ^ 2 + b ^ 2 + 1 ∈ P ^ M := by
  have h2P : (2 : R) ∈ P := Ideal.pow_le_self (by omega) h2
  suffices H : ∀ j : ℕ, ∃ c d : R, d ∈ P ∧
      d ^ 2 + 2 * (c ^ 2 + c * d + c + 1) ∈ P ^ (2 * m + 1 + j) by
    obtain ⟨c, d, -, h⟩ := H M
    refine ⟨c + d, 1 + c, ?_⟩
    have e : (c + d) ^ 2 + (1 + c) ^ 2 + 1 = d ^ 2 + 2 * (c ^ 2 + c * d + c + 1) := by ring
    rw [e]
    exact Ideal.pow_le_pow_right (by omega) h
  intro j
  induction j with
  | zero =>
    obtain ⟨π, hπ, hπ'⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP (Ideal.IsPrime.ne_top inferInstance) m
    have hs : π ^ 2 ∈ P ^ (2 * m) := by
      rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow hπ 2
    have hs' : π ^ 2 ∉ P ^ (2 * m + 1) := by
      rw [sq, two_mul]; exact mul_notMem_pow P hP hπ' hπ'
    obtain ⟨η, e, he, hη⟩ := Ideal.exists_mul_add_mem_pow_succ hP (π ^ 2) (-2) hs hs' (neg_mem h2)
    let _ := Ideal.Quotient.field P
    have : CharP (R ⧸ P) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
      have h3 := Ideal.Quotient.eq_zero_iff_mem.mpr h2P
      rwa [map_ofNat] at h3)
    obtain ⟨θ', hθ'⟩ := FiniteField.isSquare_of_char_two (F := R ⧸ P)
      (ringChar.eq_iff.mpr inferInstance) (Ideal.Quotient.mk P η)
    obtain ⟨θ, rfl⟩ := Ideal.Quotient.mk_surjective θ'
    have hθ : η - θ ^ 2 ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hθ', map_pow]; ring
    refine ⟨0, π * θ, P.mul_mem_right _ (Ideal.pow_le_self (by omega) hπ), ?_⟩
    have e2 : (π * θ) ^ 2 + 2 * (0 ^ 2 + 0 * (π * θ) + 0 + 1) = -(π ^ 2 * (η - θ ^ 2)) - e := by
      linear_combination hη
    rw [e2, add_zero]
    refine sub_mem (neg_mem ?_) he
    rw [pow_succ]; exact Ideal.mul_mem_mul hs hθ
  | succ j ih =>
    obtain ⟨c, d, hd, h⟩ := ih
    obtain ⟨x, hx, hx'⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP (Ideal.IsPrime.ne_top inferInstance) (1 + j)
    have hy : 2 * x ∈ P ^ (2 * m + 1 + j) := by
      rw [show 2 * m + 1 + j = 2 * m + (1 + j) by ring, pow_add]; exact Ideal.mul_mem_mul h2 hx
    have hy' : 2 * x ∉ P ^ (2 * m + 1 + j + 1) := by
      rw [show 2 * m + 1 + j + 1 = 2 * m + (1 + j) + 1 by ring]; exact mul_notMem_pow P hP h2' hx'
    obtain ⟨t, e, he, ht⟩ := Ideal.exists_mul_add_mem_pow_succ hP (2 * x)
      (-(d ^ 2 + 2 * (c ^ 2 + c * d + c + 1))) hy hy' (neg_mem h)
    refine ⟨c + x * t, d, hd, ?_⟩
    have e2 : d ^ 2 + 2 * ((c + x * t) ^ 2 + (c + x * t) * d + (c + x * t) + 1)
        = (2 * x) * t * (2 * c + x * t + d) - e := by
      linear_combination ht
    rw [e2]
    refine sub_mem ?_ he
    rw [show 2 * m + 1 + (j + 1) = (2 * m + 1 + j) + 1 by ring, pow_succ]
    refine Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hy) ?_
    refine add_mem (add_mem (P.mul_mem_right _ h2P) (P.mul_mem_right _ (Ideal.pow_le_self (by omega) hx))) hd

omit [IsDedekindDomain R] in
/-- Dyadic prime with even residue degree: `-1` is a sum of two squares modulo every power. -/
theorem sum_two_sq_of_root (P : Ideal R) (h2 : (2 : R) ∈ P) (z₀ : R)
    (hz : z₀ ^ 2 + z₀ + 1 ∈ P) (M : ℕ) : ∃ a b : R, a ^ 2 + b ^ 2 + 1 ∈ P ^ M := by
  suffices H : ∀ j : ℕ, ∃ z : R, z ^ 2 + z + 1 ∈ P ^ (j + 1) by
    obtain ⟨z, h⟩ := H M
    refine ⟨z, z ^ 2, ?_⟩
    have e : z ^ 2 + (z ^ 2) ^ 2 + 1 = (z ^ 2 + z + 1) * (z ^ 2 - z + 1) := by ring
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) h)
  intro j
  induction j with
  | zero => exact ⟨z₀, by simpa using hz⟩
  | succ j ih =>
    obtain ⟨z, h⟩ := ih
    refine ⟨z - (z ^ 2 + z + 1), ?_⟩
    have e : (z - (z ^ 2 + z + 1)) ^ 2 + (z - (z ^ 2 + z + 1)) + 1
        = (z ^ 2 + z + 1) * ((z ^ 2 + z + 1) - 2 * z) := by ring
    rw [e, pow_succ]
    exact Ideal.mul_mem_mul h (sub_mem (Ideal.pow_le_self (by omega) h) (P.mul_mem_right _ h2))

/-- A finite field with `4 ^ j` elements contains a root of `X ^ 2 + X + 1`. -/
theorem exists_root_of_card {k : Type*} [Field k] [Finite k] {j : ℕ}
    (hc : Nat.card k = 4 ^ j) : ∃ z : k, z ^ 2 + z + 1 = 0 := by
  classical
  have := Fintype.ofFinite k
  have h3 : 3 ∣ Nat.card kˣ := by
    rw [Nat.card_units, hc]
    simpa using Nat.sub_dvd_pow_sub_pow 4 1 j
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 3 h3
  refine ⟨(u : k), ?_⟩
  have h1 : (u : k) ^ 3 = 1 := by
    have := pow_orderOf_eq_one u
    rw [hu] at this
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  have h2 : (u : k) - 1 ≠ 0 := by
    intro h
    have : u = 1 := Units.ext (sub_eq_zero.mp h)
    rw [this, orderOf_one] at hu
    omega
  have : ((u : k) - 1) * ((u : k) ^ 2 + u + 1) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left h2

/-- A finite field with `2 ^ f` elements, `f` odd, contains no root of `X ^ 2 + X + 1`. -/
theorem no_root_of_card {k : Type*} [Field k] [Finite k] {f : ℕ} (hf : Odd f)
    (hc : Nat.card k = 2 ^ f) (z : k) : z ^ 2 + z + 1 ≠ 0 := by
  intro hz
  have h2 : (2 : k) = 0 := by
    have := Fintype.ofFinite k
    have h : ((Fintype.card k : ℕ) : k) = 0 := Nat.cast_card_eq_zero k
    rw [← Nat.card_eq_fintype_card, hc] at h
    push_cast at h
    exact pow_eq_zero_iff (by rintro rfl; simp at hf) |>.mp h
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have h1 : z ≠ 1 := by
    rintro rfl
    exact one_ne_zero (α := k) (by linear_combination hz - h2)
  have hu : orderOf (Units.mk0 z hz0) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime
    · apply Units.ext; simpa using h3
    · intro h; exact h1 (by simpa using congrArg Units.val h)
  have hd : 3 ∣ Nat.card kˣ := hu ▸ orderOf_dvd_natCard _
  rw [Nat.card_units, hc] at hd
  obtain ⟨g, rfl⟩ := hf
  have h5 : 2 ^ (2 * g + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have h6 : 1 ≤ 2 ^ (2 * g + 1) := Nat.one_le_two_pow
  generalize 2 ^ (2 * g + 1) = q at hd h5 h6
  omega

end Local
end UnitDistanceSpace

namespace UnitDistanceSpace

open scoped NumberField

section Converse

variable {K : Type*} [Field K]

theorem intCast_mul_mem_E {r : K} (hr : r ∈ E K) (m : ℤ) : (m : K) * r ∈ E K := by
  rw [← zsmul_eq_mul]; exact (E K).zsmul_mem hr m

variable [NumberField K]

/-- Every element of a number field has a nonzero integer multiple in `E`. -/
theorem exists_multiple_mem_E (r : K) : ∃ m : ℤ, m ≠ 0 ∧ (m : K) * r ∈ E K := by
  let A : Submodule ℚ K :=
    { carrier := {r | ∃ m : ℤ, m ≠ 0 ∧ (m : K) * r ∈ E K}
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
        refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
        have := add_mem (intCast_mul_mem_E ha n) (intCast_mul_mem_E hb m)
        convert this using 1
        push_cast; ring
      smul_mem' := by
        rintro q a ⟨m, hm, ha⟩
        refine ⟨m * q.den, mul_ne_zero hm (by exact_mod_cast q.den_ne_zero), ?_⟩
        have := intCast_mul_mem_E ha q.num
        convert this using 1
        have hq : (q : K) * (q.den : K) = (q.num : K) := by exact_mod_cast Rat.mul_den_eq_num q
        rw [Rat.smul_def]
        push_cast
        linear_combination (m : K) * a * hq }
  let B : Subalgebra ℚ K :=
    { carrier := {b | ∀ r ∈ A, b * r ∈ A}
      mul_mem' := fun ha hb r hr => by rw [mul_assoc]; exact ha _ (hb _ hr)
      add_mem' := fun ha hb r hr => by rw [add_mul]; exact A.add_mem (ha _ hr) (hb _ hr)
      algebraMap_mem' := fun q r hr => by
        rw [← Algebra.smul_def]; exact A.smul_mem q hr }
  have hsq : ∀ t : K, t ^ 2 ∈ B := by
    intro t
    have h1B : (1 : K) ∈ B := B.one_mem
    by_cases ht : 1 + t ^ 2 = 0
    · have : t ^ 2 = -1 := by linear_combination ht
      rw [this]; exact B.neg_mem h1B
    · have hg : (1 + t ^ 2)⁻¹ ∈ B := by
        rintro r ⟨m, hm, hr⟩
        refine ⟨4 * m, mul_ne_zero (by norm_num) hm, ?_⟩
        have := mul_mem_E hr t 0 (by simpa using ht)
        rw [show 1 + t ^ 2 + 0 ^ 2 = 1 + t ^ 2 by ring] at this
        convert this using 1
        push_cast
        rw [div_eq_mul_inv]
        ring
      have hi := B.inv_mem_of_algebraic (x := ⟨_, hg⟩) (Algebra.IsAlgebraic.isAlgebraic _)
      rw [inv_inv] at hi
      have := B.sub_mem hi h1B
      simpa using this
  have hB : ∀ t : K, t ∈ B := by
    intro t
    have h1 := B.smul_mem (B.sub_mem (hsq (t + 1)) (hsq (t - 1))) (1 / 4 : ℚ)
    convert h1 using 1
    rw [Rat.smul_def]; push_cast; ring
  have h1 : (1 : K) ∈ A := ⟨2, two_ne_zero, by simpa using two_mem_E⟩
  have := hB r 1 h1
  rwa [mul_one] at this

/-- One positive integer works for all algebraic integers at once. -/
theorem exists_common_multiple :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : 𝓞 K, (n : K) * algebraMap (𝓞 K) K x ∈ E K := by
  classical
  obtain ⟨S, hS⟩ := (Module.finite_def (R := ℤ) (M := 𝓞 K)).mp inferInstance
  choose m hm hmE using fun x : 𝓞 K => exists_multiple_mem_E (algebraMap (𝓞 K) K x)
  have key : ∀ x : 𝓞 K, ((∏ s ∈ S, m s : ℤ) : K) * algebraMap (𝓞 K) K x ∈ E K := by
    intro x
    have hx : x ∈ Submodule.span ℤ (S : Set (𝓞 K)) := by rw [hS]; trivial
    induction hx using Submodule.span_induction with
    | mem s hs =>
      rw [← Finset.mul_prod_erase S m (Finset.mem_coe.mp hs)]
      have := intCast_mul_mem_E (hmE s) (∏ s ∈ S.erase s, m s)
      convert this using 1
      push_cast; ring
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have := intCast_mul_mem_E hx a
      convert this using 1
      rw [zsmul_eq_mul, map_mul, map_intCast]; ring
  refine ⟨(∏ s ∈ S, m s).natAbs, Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun s _ => hm s), ?_⟩
  intro x
  rcases Int.natAbs_eq (∏ s ∈ S, m s) with h | h
  · have := key x
    rw [h] at this
    rwa [Int.cast_natCast] at this
  · have := neg_mem (key x)
    rw [h, Int.cast_neg, neg_mul, neg_neg, Int.cast_natCast] at this
    exact this

/-- If `-1` is a sum of two squares modulo every power of `2` in the ring of integers, then
the first basis vector is a sum of an even number of unit vectors. -/
theorem one_mem_E_of_sum_two_sq
    (h : ∀ N : ℕ, ∃ a b : 𝓞 K, (2 : 𝓞 K) ^ N ∣ a ^ 2 + b ^ 2 + 1) : (1 : K) ∈ E K := by
  have h' : ∀ N : ℕ, ∃ a b : 𝓞 K, (2 : 𝓞 K) ^ N ∣ a ^ 2 + b ^ 2 + 1 ∧ a ^ 2 + b ^ 2 + 1 ≠ 0 := by
    intro N
    obtain ⟨a, b, hab⟩ := h N
    by_cases h0 : a ^ 2 + b ^ 2 + 1 = 0
    swap
    · exact ⟨a, b, hab, h0⟩
    have h20 : (2 : 𝓞 K) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
    by_cases h1 : 2 * a + 2 ^ N = 0
    · refine ⟨a + 2 * 2 ^ N, b, ?_, ?_⟩
      · exact ⟨2 * (2 * a + 2 * 2 ^ N), by linear_combination h0⟩
      · have : (a + 2 * 2 ^ N) ^ 2 + b ^ 2 + 1 = 2 * (2 ^ N * 2 ^ N) := by
          linear_combination h0 + 2 * 2 ^ N * h1
        rw [this]
        exact mul_ne_zero two_ne_zero (mul_ne_zero h20 h20)
    · refine ⟨a + 2 ^ N, b, ⟨2 * a + 2 ^ N, by linear_combination h0⟩, ?_⟩
      have : (a + 2 ^ N) ^ 2 + b ^ 2 + 1 = 2 ^ N * (2 * a + 2 ^ N) := by linear_combination h0
      rw [this]
      exact mul_ne_zero h20 h1
  obtain ⟨n, hn, hnE⟩ := exists_common_multiple (K := K)
  obtain ⟨k, n', hn', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨a, b, ⟨δ, hδ⟩, h0⟩ := h' (k + 2)
  set φ := algebraMap (𝓞 K) K with hφ
  have hδK : φ a ^ 2 + φ b ^ 2 + 1 = 2 ^ (k + 2) * φ δ := by
    have := congrArg φ hδ
    rwa [map_add, map_add, map_pow, map_pow, map_one, map_mul, map_pow, map_ofNat] at this
  have h0K : 1 + φ a ^ 2 + φ b ^ 2 ≠ 0 := by
    intro h1
    apply h0
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_add, map_add, map_pow, map_pow, map_one, map_zero]
    linear_combination h1
  have h3 := mul_mem_E (hnE δ) (φ a) (φ b) h0K
  have h4 : 4 / (1 + φ a ^ 2 + φ b ^ 2) * (((2 ^ k * n' : ℕ) : K) * φ δ) = (n' : K) := by
    rw [div_mul_eq_mul_div, div_eq_iff h0K]
    push_cast
    linear_combination (-(n' : K)) * hδK
  rw [h4] at h3
  obtain ⟨j, rfl⟩ := hn'
  have h5 := sub_mem h3 (intCast_mul_mem_E (two_mem_E (K := K)) j)
  convert h5 using 1
  push_cast; ring

/-- If `-1` is a sum of two squares modulo every power of `2` in the ring of integers, then
the unit distance graph of `K ^ 3` has no proper colouring with two colours. -/
theorem not_colorable_of_sum_two_sq
    (h : ∀ N : ℕ, ∃ a b : 𝓞 K, (2 : 𝓞 K) ^ N ∣ a ^ 2 + b ^ 2 + 1) :
    ¬ (unitDistGraph K 3).Colorable 2 :=
  fun ⟨C⟩ => one_notMem_E C (one_mem_E_of_sum_two_sq h)

end Converse
end UnitDistanceSpace

namespace UnitDistanceSpace

open scoped NumberField
open Ideal

section Primes

variable {K : Type*} [Field K] [NumberField K]

/-- the prime ideal `(2)` of `ℤ` -/
abbrev two : Ideal ℤ := span {2}

theorem two_prime : (two).IsPrime :=
  (span_singleton_prime two_ne_zero).mpr Int.prime_two

theorem two_maximal : (two).IsMaximal :=
  have := two_prime
  IsPrime.isMaximal inferInstance (by simp)

omit [NumberField K] in
theorem map_two : (two).map (algebraMap ℤ (𝓞 K)) = span {(2 : 𝓞 K)} := by
  rw [map_span, Set.image_singleton, map_ofNat]

theorem map_two_ne : (two).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
  rw [map_two, Ne, span_singleton_eq_bot]; exact two_ne_zero

variable (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver two]

omit [NumberField K] [P.IsPrime] in
theorem two_mem_P : (2 : 𝓞 K) ∈ P := by
  have h : (2 : ℤ) ∈ P.under ℤ := by
    rw [← over_def P two]; exact mem_span_singleton_self 2
  have := mem_comap.mp h
  rwa [map_ofNat] at this

theorem P_ne_bot : P ≠ ⊥ := by
  rintro rfl
  exact two_ne_zero (α := 𝓞 K) (by simpa using two_mem_P (⊥ : Ideal (𝓞 K)))

theorem two_mem_pow_ramificationIdx : (2 : 𝓞 K) ∈ P ^ P.ramificationIdx ℤ := by
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (two) P map_two_ne, map_two, ← span_singleton_le_iff_mem,
    ← dvd_iff_le]
  exact pow_multiplicity_dvd _ _

theorem two_notMem_pow_ramificationIdx : (2 : 𝓞 K) ∉ P ^ (P.ramificationIdx ℤ + 1) := by
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (two) P map_two_ne, map_two, ← span_singleton_le_iff_mem,
    ← dvd_iff_le]
  have hfin : FiniteMultiplicity P (span {(2 : 𝓞 K)}) :=
    FiniteMultiplicity.of_not_isUnit
      (by rw [isUnit_iff]; exact IsPrime.ne_top inferInstance)
      (by rw [Ne, zero_eq_bot, span_singleton_eq_bot]; exact two_ne_zero)
  exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)

theorem card_quot : Nat.card (𝓞 K ⧸ P) = 2 ^ P.inertiaDeg ℤ := by
  have := absNorm_pow_inertiaDeg (two) P
  rw [absNorm_span_singleton, Algebra.norm_self, absNorm_apply, Submodule.cardQuot_apply] at this
  exact this.symm

/-- **Odd dyadic prime implies two colours.** -/
theorem colorable_two_of_odd (hodd : Odd (P.ramificationIdx ℤ * P.inertiaDeg ℤ)) :
    (unitDistGraph K 3).Colorable 2 := by
  obtain ⟨he, hf⟩ := Nat.odd_mul.mp hodd
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, P_ne_bot P⟩
  have hmax : P.IsMaximal := IsPrime.isMaximal inferInstance (P_ne_bot P)
  let _ := Ideal.Quotient.field P
  have hcard := card_quot P
  have hfin : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hv2 : w.valuation K 2 = WithZero.exp (-(P.ramificationIdx ℤ : ℤ)) := by
    have e : (2 : K) = algebraMap (𝓞 K) K 2 := by rw [map_ofNat]
    rw [e, w.valuation_of_algebraMap]
    apply le_antisymm
    · exact (w.intValuation_le_pow_iff_mem 2 _).mpr (two_mem_pow_ramificationIdx P)
    · have h1 := (w.intValuation_le_pow_iff_mem 2 _).not.mpr (two_notMem_pow_ramificationIdx P)
      have h0 : w.intValuation 2 ≠ 0 := w.intValuation_ne_zero _ two_ne_zero
      rw [← WithZero.exp_log h0, WithZero.exp_le_exp] at h1 ⊢
      push_cast at h1
      omega
  refine colorable_two_of_valuation (w.valuation K) ?_ ?_ ?_
  · have e : (2 : K) = algebraMap (𝓞 K) K 2 := by rw [map_ofNat]
    rw [e]; exact (w.valuation_lt_one_iff_mem 2).mpr (two_mem_P P)
  · intro x hx
    have hx0 : w.valuation K x ≠ 0 := by
      intro h0
      rw [h0, hv2] at hx
      simp at hx
    rw [hv2, ← WithZero.exp_log hx0, ← WithZero.exp_nsmul] at hx
    have h2 := WithZero.exp_injective hx
    obtain ⟨j, hj⟩ := he
    rw [hj] at h2
    simp only [nsmul_eq_mul] at h2
    push_cast at h2
    omega
  · intro x hx
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
    have hd : (d : 𝓞 K) ∉ P := d.2
    have hvd : w.valuation K (algebraMap (𝓞 K) K d) = 1 :=
      (w.valuation_eq_one_iff_notMem).mpr hd
    have hnot : n ^ 2 + n * d + (d : 𝓞 K) ^ 2 ∉ P := by
      intro hmem
      have hd0 : Ideal.Quotient.mk P (d : 𝓞 K) ≠ 0 := fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h)
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [map_add, map_add, map_pow, map_mul, map_pow] at h0
      apply no_root_of_card hf hcard (Ideal.Quotient.mk P n / Ideal.Quotient.mk P (d : 𝓞 K))
      field_simp
      linear_combination h0
    have e : (x ^ 2 + x + 1) * (algebraMap (𝓞 K) K d) ^ 2
        = algebraMap (𝓞 K) K (n ^ 2 + n * d + (d : 𝓞 K) ^ 2) := by
      rw [map_add, map_add, map_pow, map_mul, map_pow, ← hnd]; ring
    have h1 : w.valuation K ((x ^ 2 + x + 1) * (algebraMap (𝓞 K) K d) ^ 2) = 1 := by
      rw [e]; exact (w.valuation_eq_one_iff_notMem).mpr hnot
    rwa [map_mul, map_pow, hvd, one_pow, mul_one] at h1

/-- At a dyadic prime of even local degree, `-1` is a sum of two squares modulo all powers. -/
theorem local_sum_two_sq (heven : ¬ Odd (P.ramificationIdx ℤ * P.inertiaDeg ℤ)) (M : ℕ) :
    ∃ a b : 𝓞 K, a ^ 2 + b ^ 2 + 1 ∈ P ^ M := by
  have hmax : P.IsMaximal := IsPrime.isMaximal inferInstance (P_ne_bot P)
  let _ := Ideal.Quotient.field P
  have hcard := card_quot P
  have hfin : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  rw [Nat.not_odd_iff_even, Nat.even_mul] at heven
  rcases heven with he | hf
  · obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp he
    have hpos : 0 < P.ramificationIdx ℤ := ramificationIdx_pos P ℤ
    have h1 := two_mem_pow_ramificationIdx P
    have h2 := two_notMem_pow_ramificationIdx P
    rw [hm] at h1 h2
    exact sum_two_sq_of_even_ramification P (P_ne_bot P) m (by omega) h1 h2 M
  · obtain ⟨j, hj⟩ := even_iff_exists_two_mul.mp hf
    have hc4 : Nat.card (𝓞 K ⧸ P) = 4 ^ j := by rw [hcard, hj, pow_mul]; norm_num
    obtain ⟨z', hz'⟩ := exists_root_of_card hc4
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
    refine sum_two_sq_of_root P (two_mem_P P) z ?_ M
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_add, map_pow, map_one]
    exact hz'

end Primes

section Global

variable (K : Type*) [Field K] [NumberField K]

/-- Chinese remainder step. -/
theorem global_sum_two_sq
    (h : ∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver two → ∀ M : ℕ,
      ∃ a b : 𝓞 K, a ^ 2 + b ^ 2 + 1 ∈ P ^ M) (N : ℕ) :
    ∃ a b : 𝓞 K, (2 : 𝓞 K) ^ N ∣ a ^ 2 + b ^ 2 + 1 := by
  classical
  have := two_maximal
  have hfinite := IsDedekindDomain.primesOver_finite (two) (𝓞 K)
  let s : Finset (Ideal (𝓞 K)) := hfinite.toFinset
  have hs : ∀ P ∈ s, P.IsPrime ∧ P.LiesOver two := fun P hP => hfinite.mem_toFinset.mp hP
  let e : Ideal (𝓞 K) → ℕ := fun P => P.ramificationIdx ℤ * N
  have hab : ∀ P : s, ∃ a b : 𝓞 K, a ^ 2 + b ^ 2 + 1 ∈ (P : Ideal (𝓞 K)) ^ e P :=
    fun P => h P (hs P P.2).1 (hs P P.2).2 _
  choose a b hab using hab
  have hprime : ∀ P ∈ s, Prime (id P) := by
    intro P hP
    obtain ⟨h1, h2⟩ := hs P hP
    exact (prime_iff_isPrime (P_ne_bot P)).mpr h1
  obtain ⟨A, hA⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id e hprime
    (fun i _ j _ hij => hij) a
  obtain ⟨B, hB⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id e hprime
    (fun i _ j _ hij => hij) b
  refine ⟨A, B, ?_⟩
  have hmem : ∀ P ∈ s, A ^ 2 + B ^ 2 + 1 ∈ P ^ e P := by
    intro P hP
    have h1 := hA P hP
    have h2 := hB P hP
    have h3 := hab ⟨P, hP⟩
    simp only [id] at h1 h2
    have e1 : A ^ 2 + B ^ 2 + 1 = (A - a ⟨P, hP⟩) * (A + a ⟨P, hP⟩)
        + (B - b ⟨P, hP⟩) * (B + b ⟨P, hP⟩) + (a ⟨P, hP⟩ ^ 2 + b ⟨P, hP⟩ ^ 2 + 1) := by ring
    rw [e1]
    exact add_mem (add_mem (mul_mem_right _ _ h1) (mul_mem_right _ _ h2)) h3
  -- divisibility, checked at every prime
  have h2K : (algebraMap (𝓞 K) K 2) ^ N ≠ 0 := pow_ne_zero _ (by rw [map_ofNat]; exact two_ne_zero)
  obtain ⟨q, hq⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
    (algebraMap (𝓞 K) K (A ^ 2 + B ^ 2 + 1) / (algebraMap (𝓞 K) K 2) ^ N) (by
      intro w
      rw [map_div₀, map_pow]
      have hne : w.valuation K (algebraMap (𝓞 K) K 2) ≠ 0 := by
        rw [Valuation.ne_zero_iff, map_ofNat]; exact two_ne_zero
      refine div_le_one_of_le₀ ?_ zero_le
      by_cases hw : (2 : 𝓞 K) ∈ w.asIdeal
      · have hP1 : w.asIdeal.IsPrime := w.isPrime
        have hP2 : w.asIdeal.LiesOver two := by
          refine ⟨?_⟩
          have hm := two_maximal
          refine hm.eq_of_le (IsPrime.ne_top (IsPrime.under ℤ w.asIdeal)) ?_
          rw [span_singleton_le_iff_mem]
          change algebraMap ℤ (𝓞 K) 2 ∈ w.asIdeal
          rwa [map_ofNat]
        have h4 := hmem w.asIdeal (hfinite.mem_toFinset.mpr ⟨hP1, hP2⟩)
        have h5 := two_notMem_pow_ramificationIdx w.asIdeal
        rw [w.valuation_of_algebraMap, w.valuation_of_algebraMap]
        have h6 := (w.intValuation_le_pow_iff_mem _ _).mpr h4
        have h7 := (w.intValuation_le_pow_iff_mem _ _).not.mpr h5
        have h8 : w.intValuation 2 ≠ 0 := w.intValuation_ne_zero _ two_ne_zero
        refine h6.trans ?_
        have h9 : WithZero.exp (-(w.asIdeal.ramificationIdx ℤ : ℤ)) ≤ w.intValuation 2 := by
          rw [← WithZero.exp_log h8, WithZero.exp_le_exp] at h7 ⊢
          push_cast at h7
          omega
        have h10 := pow_le_pow_left₀ zero_le h9 N
        refine le_trans (le_of_eq ?_) h10
        rw [← WithZero.exp_nsmul]
        congr 1
        simp only [e, nsmul_eq_mul]
        push_cast; ring
      · rw [(w.valuation_eq_one_iff_notMem).mpr hw, one_pow]
        exact w.valuation_le_one _)
  refine ⟨q, ?_⟩
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [eq_div_iff h2K] at hq
  rw [map_mul, map_pow, ← hq]; ring

end Global
end UnitDistanceSpace

namespace UnitDistanceSpace

open scoped NumberField
open Ideal

section Main

variable (K : Type*) [Field K] [NumberField K]

/-- **Main theorem.** For a number field `K`, the following are equivalent:
1. the points of `K ^ 3` can be coloured with two colours such that points at distance one
   always get different colours;
2. some prime ideal of the ring of integers above `2` has odd local degree `e * f`;
3. for some `N`, `-1` is not a sum of two squares modulo `2 ^ N` in the ring of integers. -/
theorem main_tfae : List.TFAE [
    (unitDistGraph K 3).Colorable 2,
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.LiesOver (span {(2 : ℤ)}) ∧
      Odd (P.ramificationIdx ℤ * P.inertiaDeg ℤ),
    ∃ N : ℕ, ¬ ∃ a b : 𝓞 K, (2 : 𝓞 K) ^ N ∣ a ^ 2 + b ^ 2 + 1] := by
  tfae_have 2 → 1 := by
    rintro ⟨P, h1, h2, h3⟩
    exact colorable_two_of_odd P h3
  tfae_have 1 → 3 := by
    intro h1
    by_contra h3
    push Not at h3
    exact not_colorable_of_sum_two_sq h3 h1
  tfae_have 3 → 2 := by
    rintro ⟨N, hN⟩
    by_contra h2
    push Not at h2
    refine hN (global_sum_two_sq K (fun P hP hP2 M => ?_) N)
    exact local_sum_two_sq P (by rw [Nat.not_odd_iff_even]; simpa using h2 P hP hP2) M
  tfae_finish

/-- Main theorem as a single equivalence. -/
theorem colorable_two_iff : (unitDistGraph K 3).Colorable 2 ↔
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.LiesOver (span {(2 : ℤ)}) ∧
      Odd (P.ramificationIdx ℤ * P.inertiaDeg ℤ) :=
  (main_tfae K).out 0 1

/-- Number fields of odd degree: two colours suffice for `K ^ 3`. -/
theorem colorable_two_of_odd_finrank (h : Odd (Module.finrank ℚ K)) :
    (unitDistGraph K 3).Colorable 2 := by
  classical
  have := two_maximal
  have := (IsDedekindDomain.primesOver_finite (two) (𝓞 K)).fintype
  rw [colorable_two_iff]
  by_contra hcon
  push Not at hcon
  have hsum := sum_ramification_inertia_eq_finrank (two) (𝓞 K)
  rw [NumberField.RingOfIntegers.rank] at hsum
  rw [← hsum, ← Nat.not_even_iff_odd] at h
  apply h
  apply Finset.even_sum
  intro q _
  simpa using hcon q.1 q.2.1 q.2.2

end Main
end UnitDistanceSpace

namespace UnitDistanceSpace

section General

variable {K L : Type*} [Field K] [Field L]

/-- A field embedding induces a graph homomorphism of unit distance graphs. -/
theorem colorable_of_ringHom (f : K →+* L) {n c : ℕ} (h : (unitDistGraph L n).Colorable c) :
    (unitDistGraph K n).Colorable c := by
  refine h.of_hom (⟨fun p i => f (p i), ?_⟩ : unitDistGraph K n →g unitDistGraph L n)
  intro p q hpq
  change ∑ i, (f (p i) - f (q i)) ^ 2 = 1
  have h1 : ∑ i, (p i - q i) ^ 2 = 1 := hpq
  rw [← map_one f, ← h1, map_sum]
  simp

/-- Adding coordinates: colourings restrict to smaller dimension. -/
theorem colorable_of_le {m n c : ℕ} (hmn : m ≤ n) (h : (unitDistGraph K n).Colorable c) :
    (unitDistGraph K m).Colorable c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine h.of_hom (⟨fun p => Fin.append p (0 : Fin k → K), ?_⟩ :
    unitDistGraph K m →g unitDistGraph K (m + k))
  intro p q hpq
  change ∑ i, (Fin.append p (0 : Fin k → K) i - Fin.append q (0 : Fin k → K) i) ^ 2 = 1
  have h1 : ∑ i, (p i - q i) ^ 2 = 1 := hpq
  rw [Fin.sum_univ_add]
  simp [h1]

/-- In dimension at least four two colours never suffice (characteristic not two): there is
a triangle with all sides of length one. -/
theorem not_colorable_two_of_four_le (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 4 ≤ n) :
    ¬ (unitDistGraph K n).Colorable 2 := by
  intro h
  obtain ⟨C⟩ := colorable_of_le hn h
  let u : Fin 4 → K := ![1, 0, 0, 0]
  let w : Fin 4 → K := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  have h1 : C u ≠ C 0 := C.valid (by
    change ∑ i, (u i - (0 : Fin 4 → K) i) ^ 2 = 1
    simp [u, Fin.sum_univ_four])
  have h3 : C w ≠ C 0 := C.valid (by
    change ∑ i, (w i - (0 : Fin 4 → K) i) ^ 2 = 1
    simp [w, Fin.sum_univ_four]; field_simp; norm_num)
  have h4 : C u ≠ C w := C.valid (by
    change ∑ i, (u i - w i) ^ 2 = 1
    simp [u, w, Fin.sum_univ_four]; field_simp; norm_num)
  omega

/-- If two colours suffice in dimension `n + 1`, the chromatic number is exactly two. -/
theorem chromaticNumber_eq_two {n : ℕ} (h : (unitDistGraph K (n + 1)).Colorable 2) :
    (unitDistGraph K (n + 1)).chromaticNumber = 2 := by
  apply le_antisymm h.chromaticNumber_le
  have hadj : (unitDistGraph K (n + 1)).Adj (Pi.single 0 1) 0 := by
    change ∑ i, ((Pi.single 0 1 : Fin (n + 1) → K) i - (0 : Fin (n + 1) → K) i) ^ 2 = 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  exact SimpleGraph.two_le_chromaticNumber_of_adj hadj

end General
end UnitDistanceSpace

namespace UnitDistanceSpace

/-- Two colours suffice for the unit distance graph of the 2-adic space `ℚ_[2] ^ 3`. -/
theorem padic_colorable : (unitDistGraph ℚ_[2] 3).Colorable 2 := by
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    have := Padic.norm_p (p := 2)
    simpa using this
  refine colorable_two_of_valuation (NormedField.valuation (K := ℚ_[2])) ?_ ?_ ?_
  · rw [NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, h2]; norm_num
  · intro x hx
    rw [NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_inj,
      NNReal.coe_pow, coe_nnnorm, coe_nnnorm, h2] at hx
    have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    rw [Padic.norm_eq_zpow_neg_valuation hx0, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one] at hx
    have h3 := zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num) (by exact_mod_cast hx)
    push_cast at h3
    omega
  · intro x hx
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm] at hx
    let y : ℤ_[2] := ⟨x, by simpa using hx⟩
    have h1 : PadicInt.toZMod (y ^ 2 + y + 1) ≠ 0 := by
      rw [map_add, map_add, map_pow, map_one]
      generalize PadicInt.toZMod y = t
      revert t; decide
    have hu : IsUnit (y ^ 2 + y + 1) := by
      by_contra hn
      apply h1
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact hn
    have h4 := PadicInt.isUnit_iff.mp hu
    rw [NormedField.valuation_apply, ← NNReal.coe_inj, coe_nnnorm]
    exact h4

/-- An integer congruent to one modulo eight is a square in the 2-adic numbers. -/
theorem exists_padic_sqrt {d : ℤ} (hd : d % 8 = 1) : ∃ z : ℚ_[2], z ^ 2 = d := by
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C (d : ℤ_[2])
  have e1 : F.aeval (1 : ℤ_[2]) = ((1 - d : ℤ) : ℤ_[2]) := by simp [F]
  have e2 : F.derivative.aeval (1 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by
    simp [F]; norm_num
  have hnorm : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [e1, e2, PadicInt.norm_p]
    have h8 : ‖((1 - d : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) := by
      rw [PadicInt.norm_int_le_pow_iff_dvd]
      norm_num
      omega
    refine lt_of_le_of_lt h8 ?_
    norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_⟩
  have h5 : z ^ 2 = (d : ℤ_[2]) := by
    have : z ^ 2 - (d : ℤ_[2]) = 0 := by simpa [F] using hz
    linear_combination this
  exact_mod_cast congrArg ((↑) : ℤ_[2] → ℚ_[2]) h5

end UnitDistanceSpace

namespace UnitDistanceSpace

open scoped NumberField
open Ideal

section Quadratic

variable {K : Type*} [Field K] [NumberField K] (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver two]

theorem mem_or_sub_one_mem (hf : P.inertiaDeg ℤ = 1) (x : 𝓞 K) : x ∈ P ∨ x - 1 ∈ P := by
  have hmax : P.IsMaximal := IsPrime.isMaximal inferInstance (P_ne_bot P)
  let _ := Ideal.Quotient.field P
  have hcard := card_quot P
  rw [hf, pow_one] at hcard
  have hfin : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have := Fintype.ofFinite (𝓞 K ⧸ P)
  have h1 := FiniteField.pow_card (Ideal.Quotient.mk P x)
  rw [← Nat.card_eq_fintype_card, hcard] at h1
  have h2 : Ideal.Quotient.mk P x * (Ideal.Quotient.mk P x - 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mp h)
  · refine Or.inr (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    rw [map_sub, map_one]; exact h

theorem two_pow_notMem (he : P.ramificationIdx ℤ = 1) (j : ℕ) : (2 : 𝓞 K) ^ j ∉ P ^ (j + 1) := by
  have h2 := two_notMem_pow_ramificationIdx P
  rw [he] at h2
  induction j with
  | zero =>
    intro h
    exact IsPrime.ne_top (I := P) inferInstance ((eq_top_iff_one P).mpr (by simpa using h))
  | succ j ih =>
    rw [pow_succ (2 : 𝓞 K) j]
    exact mul_notMem_pow P (P_ne_bot P) ih h2

/-- At a prime of local degree one every algebraic integer is close to a rational integer. -/
theorem exists_int_approx (he : P.ramificationIdx ℤ = 1) (hf : P.inertiaDeg ℤ = 1)
    (x : 𝓞 K) (j : ℕ) : ∃ n : ℤ, x - n ∈ P ^ j := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨t, e, he', hte⟩ := exists_mul_add_mem_pow_succ (P_ne_bot P) ((2 : 𝓞 K) ^ j) (x - n)
      (pow_mem_pow (two_mem_P P) j) (two_pow_notMem P he j) hn
    rcases mem_or_sub_one_mem P hf t with h | h
    · refine ⟨n, ?_⟩
      rw [← hte, pow_succ]
      exact add_mem (mul_mem_mul (pow_mem_pow (two_mem_P P) j) h) (by rwa [← pow_succ])
    · refine ⟨n + 2 ^ j, ?_⟩
      have e1 : x - ((n + 2 ^ j : ℤ) : 𝓞 K) = 2 ^ j * (t - 1) + e := by
        push_cast; linear_combination -hte
      rw [e1, pow_succ]
      exact add_mem (mul_mem_mul (pow_mem_pow (two_mem_P P) j) h) (by rwa [← pow_succ])

theorem two_pow_dvd_of_mem (he : P.ramificationIdx ℤ = 1) (j : ℕ) :
    ∀ k : ℤ, (k : 𝓞 K) ∈ P ^ j → 2 ^ j ∣ k := by
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hk
    have hkP : (k : 𝓞 K) ∈ P := pow_le_self (by omega) hk
    obtain ⟨l, hl | hl⟩ := Int.even_or_odd' k
    · subst hl
      have h3 : (l : 𝓞 K) ∈ P ^ j := by
        rcases j with _ | j
        · simp
        · by_contra hcon
          have h2 := two_notMem_pow_ramificationIdx P
          rw [he] at h2
          apply mul_notMem_pow P (P_ne_bot P) h2 hcon
          push_cast at hk
          rwa [show 1 + j + 1 = j + 1 + 1 by ring]
      rw [pow_succ, mul_comm]
      exact mul_dvd_mul_left 2 (ih l h3)
    · exfalso
      apply IsPrime.ne_top (I := P) inferInstance
      rw [eq_top_iff_one]
      have e1 : (1 : 𝓞 K) = k - 2 * l := by rw [hl]; push_cast; ring
      rw [e1]
      exact sub_mem hkP (P.mul_mem_right _ (two_mem_P P))

/-- If the prime `P` above two has `e * f` odd in a quadratic field containing `√d`, `d`
squarefree, then `d` is one modulo eight. -/
theorem mod_eight_of_odd (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : Squarefree d)
    {θ : 𝓞 K} (hθ : θ ^ 2 = d) (hodd : Odd (P.ramificationIdx ℤ * P.inertiaDeg ℤ)) :
    d % 8 = 1 := by
  classical
  have := two_maximal
  have := (IsDedekindDomain.primesOver_finite (two) (𝓞 K)).fintype
  have hsum := sum_ramification_inertia_eq_finrank (two) (𝓞 K)
  rw [NumberField.RingOfIntegers.rank, hK] at hsum
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun q : (two).primesOver (𝓞 K) => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨P, inferInstance, inferInstance⟩)
  rw [hsum] at hle
  have h1 : P.ramificationIdx ℤ * P.inertiaDeg ℤ = 1 := by
    obtain ⟨j, hj⟩ := hodd
    simp only at hle
    omega
  have he := Nat.eq_one_of_mul_eq_one_right h1
  have hf := Nat.eq_one_of_mul_eq_one_left h1
  obtain ⟨n, hn⟩ := exists_int_approx P he hf θ 3
  have h8 : (2 : ℤ) ^ 3 ∣ d - n ^ 2 := by
    apply two_pow_dvd_of_mem P he 3
    have e1 : ((d - n ^ 2 : ℤ) : 𝓞 K) = (θ - n) * (θ + n) := by
      push_cast; rw [← hθ]; ring
    rw [e1]; exact Ideal.mul_mem_right _ _ hn
  have h4 : ¬ (2 * 2 : ℤ) ∣ d := fun h => by
    have := hd 2 h
    rw [Int.isUnit_iff] at this
    omega
  have h5 : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
    have h6 : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨
      n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases h6 with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  generalize n ^ 2 = m at h8 h5
  omega

end Quadratic
end UnitDistanceSpace

namespace UnitDistanceSpace

/-- A quadratic field `ℚ(√d)` embeds into every field of characteristic zero in which `d` is
a square. -/
theorem nonempty_ringHom_of_sqrt {K L : Type*} [Field K] [NumberField K] [Field L] [CharZero L]
    (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {θ : K} (hθ : θ ^ 2 = d) {z : L} (hz : z ^ 2 = d) : Nonempty (K →+* L) := by
  have hsimple : IsSimpleOrder (IntermediateField ℚ K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (by rw [hK]; exact Nat.prime_two)
  have htop : IntermediateField.adjoin ℚ {θ} = ⊤ := by
    rcases eq_bot_or_eq_top (IntermediateField.adjoin ℚ {θ}) with h | h
    · exfalso
      rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
      obtain ⟨q, rfl⟩ := h
      have hq : q ^ 2 = (d : ℚ) := by
        apply (algebraMap ℚ K).injective
        rw [map_pow, hθ]; simp
      have hsq : IsSquare d := by
        rw [← Rat.isSquare_intCast_iff]
        exact ⟨q, by rw [← hq, sq]⟩
      obtain ⟨m, rfl⟩ := hsq
      have hm := hd m (dvd_refl _)
      rcases Int.isUnit_iff.mp hm with rfl | rfl <;> simp at hd1
    · exact h
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hdvd : minpoly ℚ θ ∣ Polynomial.X ^ 2 - Polynomial.C (d : ℚ) := by
    apply minpoly.dvd
    simp [hθ]
  have hsplit : ((Polynomial.X ^ 2 - Polynomial.C (d : ℚ)).map (algebraMap ℚ L)).Splits := by
    have e : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)).map (algebraMap ℚ L)
        = (Polynomial.X - Polynomial.C z) * (Polynomial.X + Polynomial.C z) := by
      have h1 : (Polynomial.C (d : L)) = Polynomial.C z ^ 2 := by rw [← map_pow, hz]
      have h3 : algebraMap ℚ L (d : ℚ) = (d : L) := map_intCast _ d
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, h3, h1]
      ring
    rw [e]
    exact (Polynomial.Splits.X_sub_C z).mul (Polynomial.Splits.X_add_C z)
  obtain ⟨f⟩ := IntermediateField.nonempty_algHom_of_adjoin_splits (F := ℚ) (E := K) (K := L)
    (S := {θ}) (by
      rintro s rfl
      refine ⟨hint, hsplit.of_dvd ?_ (Polynomial.map_dvd _ hdvd)⟩
      exact Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero two_pos _)) htop
  exact ⟨f.toRingHom⟩

end UnitDistanceSpace

namespace UnitDistanceSpace

section Polygon

variable {K : Type*} [Field K]

/-- An even sum of unit vectors, written as a list of even length. -/
theorem EvenSum.exists_list {x : Fin 3 → K} (hx : EvenSum x) :
    ∃ l : List (Fin 3 → K), Even l.length ∧ (∀ u ∈ l, ∑ i, u i ^ 2 = 1) ∧ l.sum = x := by
  induction hx with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | @step x u w _ hu hw ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    refine ⟨u :: w :: l, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      exact (h1.add_one).add_one
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hu
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hw
      · exact h2 v hv
    · simp only [List.sum_cons, h3]; abel

/-- Walking along a list of unit vectors changes the colour exactly for odd length. -/
theorem color_walk (C : (unitDistGraph K 3).Coloring (Fin 2)) (l : List (Fin 3 → K))
    (hl : ∀ u ∈ l, ∑ i, u i ^ 2 = 1) :
    ∀ p, (Even l.length → C (p + l.sum) = C p) ∧ (Odd l.length → C (p + l.sum) ≠ C p) := by
  induction l with
  | nil => intro p; simp
  | cons u l ih =>
    intro p
    have h1 : C (p + u) ≠ C p := C.valid (by
      change ∑ i, ((p + u) i - p i) ^ 2 = 1
      simpa using hl u (by simp))
    obtain ⟨h2, h3⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)) (p + u)
    have e : p + (u :: l).sum = p + u + l.sum := by rw [List.sum_cons, add_assoc]
    rw [e, List.length_cons]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h4 := h3 (by simpa using (Nat.even_add_one.mp h))
      omega
    · have h4 := h2 (by simpa using (Nat.odd_add_one.mp h))
      rw [h4]; exact h1

/-- There is a closed polygon with an odd number of sides, all of length one, in `K ^ 3`. -/
def HasOddUnitPolygon (K : Type*) [Field K] : Prop :=
  ∃ l : List (Fin 3 → K), Odd l.length ∧ (∀ u ∈ l, ∑ i, u i ^ 2 = 1) ∧ l.sum = 0

theorem not_colorable_of_polygon (h : HasOddUnitPolygon K) : ¬ (unitDistGraph K 3).Colorable 2 := by
  rintro ⟨C⟩
  obtain ⟨l, h1, h2, h3⟩ := h
  have h4 := (color_walk C l h2 0).2 h1
  rw [h3, add_zero] at h4
  exact h4 rfl

theorem polygon_of_one_mem_E (h : (1 : K) ∈ E K) : HasOddUnitPolygon K := by
  have h1 : EvenSum ((1 : K) • (e₁ : Fin 3 → K)) := h
  obtain ⟨l, h2, h3, h4⟩ := h1.exists_list
  refine ⟨(-e₁) :: l, ?_, ?_, ?_⟩
  · rw [List.length_cons]; exact h2.add_one
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simpa using unit_e₁ (K := K)
    · exact h3 v hv
  · rw [List.sum_cons, h4, one_smul]; simp

end Polygon
end UnitDistanceSpace

namespace UnitDistanceSpace

/-- Reformulation inside Euclidean space: for a subfield `K` of the real numbers that is a number
field, the points of `ℝ ^ 3` with all coordinates in `K` can be coloured with two colours without
a monochromatic pair at distance one if and only if `K` has a prime above `2` with `e * f` odd. -/
theorem euclidean_two_coloring_iff (K : Subfield ℝ) [NumberField K] :
    (∃ c : EuclideanSpace ℝ (Fin 3) → Fin 2,
      ∀ x y : EuclideanSpace ℝ (Fin 3), (∀ i, x i ∈ K) → (∀ i, y i ∈ K) →
        dist x y = 1 → c x ≠ c y) ↔
    ∃ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime ∧ P.LiesOver (Ideal.span {(2 : ℤ)}) ∧
      Odd (P.ramificationIdx ℤ * P.inertiaDeg ℤ) := by
  classical
  rw [← colorable_two_iff]
  have hdist : ∀ x y : EuclideanSpace ℝ (Fin 3), dist x y = 1 ↔ ∑ i, (x i - y i) ^ 2 = 1 := by
    intro x y
    rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one]
    simp [Real.dist_eq, sq_abs]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun p : Fin 3 → K => c (WithLp.toLp 2 fun i => ((p i : K) : ℝ))) ?_⟩
    intro p q hpq
    apply hc _ _ (fun i => (p i).2) (fun i => (q i).2)
    rw [hdist]
    have h1 : ∑ i, (p i - q i) ^ 2 = 1 := hpq
    have h2 := congrArg (K.subtype) h1
    simpa using h2
  · rintro ⟨C⟩
    refine ⟨fun x => if h : ∀ i, x i ∈ K then C (fun i => ⟨x i, h i⟩) else 0, ?_⟩
    intro x y hx hy hxy
    simp only [dif_pos hx, dif_pos hy]
    apply C.valid
    change ∑ i, ((⟨x i, hx i⟩ : K) - ⟨y i, hy i⟩) ^ 2 = 1
    apply Subtype.ext
    rw [hdist] at hxy
    push_cast
    simpa using hxy

end UnitDistanceSpace

namespace UnitDistanceSpace

open scoped NumberField

section Consequences

variable (K : Type*) [Field K] [NumberField K]

/-- Closed polygons with an odd number of sides, all of length one, exist in `K ^ 3` exactly
when every prime ideal above `2` has even local degree `e * f`. -/
theorem hasOddUnitPolygon_iff : HasOddUnitPolygon K ↔
    ∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver (Ideal.span {(2 : ℤ)}) →
      Even (P.ramificationIdx ℤ * P.inertiaDeg ℤ) := by
  constructor
  · intro h P h1 h2
    by_contra h3
    exact not_colorable_of_polygon h (colorable_two_of_odd P (Nat.not_even_iff_odd.mp h3))
  · intro h
    refine polygon_of_one_mem_E (one_mem_E_of_sum_two_sq (global_sum_two_sq K ?_))
    intro P h1 h2 M
    exact local_sum_two_sq P (Nat.not_odd_iff_even.mpr (h P h1 h2)) M

/-- For a number field of odd degree the chromatic number of `K ^ 3` is exactly two. -/
theorem chromaticNumber_of_odd_finrank (h : Odd (Module.finrank ℚ K)) :
    (unitDistGraph K 3).chromaticNumber = 2 :=
  chromaticNumber_eq_two (colorable_two_of_odd_finrank K h)

/-- The known case `K = ℚ` (Benda and Perles), recovered as a check. -/
theorem chromaticNumber_rat : (unitDistGraph ℚ 3).chromaticNumber = 2 :=
  chromaticNumber_of_odd_finrank ℚ (by rw [Module.finrank_self]; exact odd_one)

/-- Quadratic fields `ℚ(√d)`, `d ≠ 1` squarefree: `K ^ 3` is two-colourable exactly for
`d ≡ 1 (mod 8)`. -/
theorem quadratic_iff (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {θ : K} (hθ : θ ^ 2 = d) : (unitDistGraph K 3).Colorable 2 ↔ d % 8 = 1 := by
  constructor
  · intro h
    obtain ⟨P, h1, h2, h3⟩ := (colorable_two_iff K).mp h
    have hint : IsIntegral ℤ θ := by
      apply IsIntegral.of_pow two_pos
      rw [hθ]
      exact isIntegral_algebraMap (R := ℤ) (A := K) (x := d)
    obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, algebraMap (𝓞 K) K t = θ := ⟨⟨θ, hint⟩, rfl⟩
    have ht2 : t ^ 2 = (d : 𝓞 K) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_pow, ht, hθ, map_intCast]
    exact mod_eight_of_odd P hK hd ht2 h3
  · intro h
    obtain ⟨z, hz⟩ := exists_padic_sqrt h
    obtain ⟨f⟩ := nonempty_ringHom_of_sqrt hK hd hd1 hθ hz
    exact colorable_of_ringHom f padic_colorable

/-- The dimension is sharp: from dimension four on, two colours never suffice. -/
theorem not_colorable_two_numberField {n : ℕ} (hn : 4 ≤ n) : ¬ (unitDistGraph K n).Colorable 2 :=
  not_colorable_two_of_four_le two_ne_zero hn

end Consequences
end UnitDistanceSpace

#print axioms UnitDistanceSpace.main_tfae
#print axioms UnitDistanceSpace.colorable_two_iff
#print axioms UnitDistanceSpace.colorable_two_of_odd_finrank
#print axioms UnitDistanceSpace.hasOddUnitPolygon_iff
#print axioms UnitDistanceSpace.chromaticNumber_of_odd_finrank
#print axioms UnitDistanceSpace.quadratic_iff
#print axioms UnitDistanceSpace.euclidean_two_coloring_iff
#print axioms UnitDistanceSpace.colorable_two_of_valuation
#print axioms UnitDistanceSpace.padic_colorable
#print axioms UnitDistanceSpace.not_colorable_two_numberField
#print axioms UnitDistanceSpace.chromaticNumber_rat
