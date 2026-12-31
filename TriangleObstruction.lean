import SymmetricPentagons
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The obstruction to a rational triangle and the odd girth

We prove the necessary direction of Noble's triangle criterion by a rational
reflection and an elementary parity argument for the Eisenstein norm. This
part uses no theorem on prime patterns.
-/

open UnitDistanceSpace
namespace RationalPentagons

/-- The arithmetic set T of Brouwer, Joe and Noble. An odd valuation
detects exactly the primes dividing the squarefree part. -/
def InT (t : ℕ) : Prop :=
  t % 4 = 2 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p % 3 = 2 ∧ Odd (padicValNat p t)

def cross (a b : Point) : Point :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cross_sq (a b : Point) :
    sq (cross a b) = sq a * sq b - dot a b ^ 2 := by
  simp [sq, dot, cross, Fin.sum_univ_succ]
  ring

theorem cross_perp (a b : Point) : dot a (cross a b) = 0 := by
  simp [dot, cross, Fin.sum_univ_succ]
  ring

theorem normal_of_triangle {a b : Point} {t : ℚ} (ht : 0 < t)
    (ha : sq a = t) (hb : sq b = t) (hc : sq (a - b) = t) :
    ∃ n : Point, sq n = 3 ∧ dot a n = 0 := by
  rw [sq_sub, ha, hb] at hc
  have hd : dot a b = t / 2 := by linarith
  refine ⟨(2 / t) • cross a b, ?_, ?_⟩
  · rw [sq_scale, cross_sq, ha, hb, hd]
    field_simp
    ring
  rw [dot_scale, cross_perp, mul_zero]

theorem dot_sub (a b c : Point) : dot a (b - c) = dot a b - dot a c := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

theorem sq_zero {v : Point} (h : sq v = 0) : v = 0 := by
  have h₁ : ∀ i, v i * v i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i => v i * v i)
      (fun i _ => mul_self_nonneg _)).mp h i (by simp)
  funext i
  simpa using h₁ i

/-- Reflect both vectors in the perpendicular bisector of the normals. -/
theorem move_normal {n v a : Point} (hn : sq n = sq v) (ha : dot a n = 0) :
    ∃ b : Point, sq b = sq a ∧ dot b v = 0 := by
  by_cases h : sq (n - v) = 0
  · exact ⟨a, rfl, (sub_eq_zero.mp (sq_zero h)) ▸ ha⟩
  let c := 2 * dot a (n - v) / sq (n - v)
  have hc : c * sq (n - v) = 2 * dot a (n - v) := div_mul_cancel₀ _ h
  refine ⟨a - c • (n - v), ?_, ?_⟩
  · rw [sq_sub, dot_scale, sq_scale]
    linear_combination c * hc
  rw [dot_flip, dot_sub, dot_scale, dot_sub, dot_flip v a, dot_flip v n]
  rw [sq_sub, hn, dot_sub, ha] at hc
  change dot a v - c * (dot n v - sq v) = 0
  linear_combination hc / 2

/-- A triangle forces t/2 to be represented by the Eisenstein norm. -/
theorem triangle_norm {t : ℕ} {u v w : Point} (hu : (graph t).Adj u v)
    (hv : (graph t).Adj v w) (hw : (graph t).Adj w u) :
    ∃ x y : ℚ, (t : ℚ) = 2 * (x ^ 2 + x * y + y ^ 2) := by
  have h : sq ((u - v) - (w - v)) = t := by
    rw [sub_sub_sub_cancel_right]
    exact hw.symm.2
  obtain ⟨n,hn,hu'⟩ := normal_of_triangle (by exact_mod_cast hu.1) hu.2 hv.symm.2 h
  have h₁ : sq (![1,1,1] : Point) = 3 := by norm_num [sq,dot,Fin.sum_univ_succ]
  obtain ⟨b,hb,hb'⟩ := move_normal (hn.trans h₁.symm) hu'
  rw [hu.2] at hb
  simp [sq, dot, Fin.sum_univ_succ] at hb hb'
  refine ⟨b 0, b 1, ?_⟩
  linear_combination -hb + (b 2 - b 0 - b 1) * hb'

theorem cube_inverse {p : ℕ} [Fact p.Prime] (h : p % 3 = 2) (x : ZMod p) :
    (x ^ 3) ^ (2 * (p / 3) + 1) = x := by
  rw [← pow_mul, show 3 * (2 * (p / 3) + 1) = p + (p - 1) by omega,
    pow_add, ZMod.pow_card]
  by_cases hx : x = 0
  · simp [hx]
  rw [ZMod.pow_card_sub_one_eq_one hx, mul_one]

theorem residue_obstruction {p : ℕ} [Fact p.Prime] (h : p % 3 = 2)
    {x y : ZMod p} (hz : x ^ 2 + x * y + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have e : x ^ 3 = y ^ 3 := by linear_combination (x - y) * hz
  have e' : x = y := by rw [← cube_inverse h x, e, cube_inverse h]
  subst y
  have h₃ : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h'
    have := Nat.le_of_dvd (by decide : 0 < 3) h'
    interval_cases p <;> omega
  have h₀ : 3 * x ^ 2 = 0 := by linear_combination hz
  have hx := sq_eq_zero_iff.mp ((mul_eq_zero.mp h₀).resolve_left h₃)
  exact ⟨hx,hx⟩

theorem primitive_norm {p : ℕ} [hp : Fact p.Prime] (h : p % 3 = 2)
    {a b : ℤ} (hc : IsCoprime a b) :
    ¬ (p : ℤ) ∣ a ^ 2 + a * b + b ^ 2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  intro hx
  obtain ⟨ha,hb⟩ := residue_obstruction h hx
  obtain ⟨u,v,huv⟩ := hc
  have eq : (u : ZMod p) * a + v * b = 1 := by
    simpa using congrArg (Int.cast : ℤ → ZMod p) huv
  simp [ha,hb] at eq

/-- Every nonzero rational Eisenstein norm is a rational square times
an integer prime to p. -/
theorem square_times_unit {p : ℕ} [Fact p.Prime] (h : p % 3 = 2)
    {x y : ℚ} (hxy : x ^ 2 + x * y + y ^ 2 ≠ 0) :
    ∃ (z : ℚ) (u : ℤ), z ≠ 0 ∧ ¬ (p : ℤ) ∣ u ∧
      x ^ 2 + x * y + y ^ 2 = z ^ 2 * u := by
  by_cases hy : y = 0
  · subst y
    refine ⟨x,1,?_,(Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_one,by simp⟩
    exact fun hx => hxy (by simp [hx])
  let r := x / y
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  refine ⟨y / r.den, _, div_ne_zero hy hd, primitive_norm h r.isCoprime_num_den, ?_⟩
  have e : x = (y / r.den) * r.num := by
    calc
      x = y * r := by dsimp [r]; field_simp
      _ = _ := by
        conv_lhs => rw [← r.num_div_den]
        ring
  push_cast
  rw [e]
  field_simp

theorem even_at_inert {t p : ℕ} [hp : Fact p.Prime] (ht : 0 < t)
    (ho : Odd p) (h : p % 3 = 2) {x y : ℚ}
    (e : (t : ℚ) = 2 * (x ^ 2 + x * y + y ^ 2)) : Even (padicValNat p t) := by
  have hxy : x ^ 2 + x * y + y ^ 2 ≠ 0 := by
    have ht' : 0 < (t : ℚ) := by positivity
    linarith
  obtain ⟨z,u,hz,hu,hzu⟩ := square_times_unit h hxy
  rw [hzu] at e
  have hu' : (u : ℚ) ≠ 0 := by
    exact_mod_cast (show u ≠ 0 from fun e => hu (e ▸ dvd_zero _))
  have hp2 : ¬ p ∣ 2 := by
    intro h'
    have he := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h'
    rw [he] at ho
    exact absurd ho (by decide)
  have hval : padicValRat p 2 = 0 := by
    simpa using (padicValRat.of_nat (p := p) (n := 2)).trans (by rw [padicValNat.eq_zero_of_not_dvd hp2]; rfl)
  rw [← Int.even_coe_nat, ← padicValRat.of_nat, e]
  rw [padicValRat.mul (by decide : (2 : ℚ) ≠ 0) (mul_ne_zero (pow_ne_zero 2 hz) hu'),
    padicValRat.mul (pow_ne_zero 2 hz) hu', padicValRat.pow, hval,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hu]
  simp

/-- Necessary half of the rational triangle criterion. -/
theorem triangle_free {t : ℕ} (ht : InT t) :
    ¬ ∃ x y z : Point, (graph t).Adj x y ∧ (graph t).Adj y z ∧ (graph t).Adj z x := by
  obtain ⟨-,p,hp,ho,h,hp'⟩ := ht
  have := Fact.mk hp
  rintro ⟨x,y,z,hu,hv,hw⟩
  obtain ⟨a,b,e⟩ := triangle_norm hu hv hw
  have hev := even_at_inert hu.1 ho h e
  rw [Nat.even_iff] at hev
  rw [Nat.odd_iff] at hp'
  omega

/-- Brouwer, Joe and Noble, Conjecture 2, conditional in this Lean library
on the four-form prime-value theorem. -/
theorem bjn_of_prime_forms (primes : FourPrimeForms) {t : ℕ} (ht : InT t) :
    oddGirth (graph t) = 5 := by
  have ht' := ht.1
  have hm : Odd (t / 2) := by rw [Nat.odd_iff]; omega
  apply oddGirth_eq_five _ (triangle_free ht)
  apply girth_le_of_symmetric
  simpa only [show 2 * (t / 2) = t by omega] using symmetric_of_prime_forms primes hm

end RationalPentagons
