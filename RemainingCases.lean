/-
The two classical remaining cases for rational distance graphs in dimension three.
Project initiated by Jonathan Radeck. Formal proofs and Lean text: Claude Opus 5.6 (AI).
Known results, reproved here:
* triangles: M. Noble, Isosceles triangles in Q^3, Integers 18 (2018), Article A9, Theorem 6;
* two colours for odd t: P. D. Johnson Jr., Two-colorings of a dense subgroup of Q^n that forbid
  many distances, Discrete Math. 79 (1989/1990), 191-195;
* no two colours for t twice odd: T. Chow, Distances forbidden by two-colorings of Q^3 and A_n,
  Discrete Math. 115 (1993), 95-102.
The attributions to Johnson and Chow follow the survey in the introduction of Joe and Noble,
arXiv 2303.09513.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/
import InducedCyclesApplications

/-!
# Triangles at twice odd squared lengths, and two colours at odd squared lengths

`graph t` joins two points of `ℚ ^ 3` at squared distance `t`. All statements are unconditional.

* `triangle_of_not_inT`, `oddGirth_eq_three_iff_not_inT`: for `t ≡ 2 (mod 4)` there is a rational
  equilateral triangle of squared side `t` exactly when `t` is not in the set `InT`. This is the
  known triangle criterion, Theorem 6 of Noble. The necessary half is `triangle_free`. For the
  other half `t / 2` is written as `x ^ 2 + 3 * y ^ 2` over `ℚ`, prime by prime, and the triangle
  lies in a plane parallel to `x + y + z = 0`.
* `lengths_of_not_inT`: then the induced cycles have all lengths from three on.
* `graph_colorable_two_of_odd`, `oddGirth_of_odd`: for odd `t` the graph is bipartite (Johnson).
  The coordinates of an edge have odd denominators, and the sum of the numerators is odd.
* `no_edge_of_seven`, `edge_iff`: for `t ≡ 7 (mod 8)` there is no edge at all.
* `oddGirth_ne_top`, `graph_colorable_two_iff`: for `t ≡ 2 (mod 4)` there is a closed walk of odd
  length, so for `t` not divisible by four two colours suffice exactly when `t` is odd (Chow).
* `lengths_of_odd`: for the other odd `t` the lengths are the even numbers from four on.

No claim about priority is made.
-/

open SimpleGraph UnitDistanceSpace InducedCycles

namespace RationalPentagons

/-! ## The norm form `x ^ 2 + 3 * y ^ 2` -/

theorem NormValue.mul {t a b : ℕ} (ha : NormValue t a) (hb : NormValue t b) :
    NormValue t (a * b) := by
  obtain ⟨x, y, h⟩ := ha
  obtain ⟨u, v, h'⟩ := hb
  refine ⟨x * u - t * y * v, x * v + y * u, ?_⟩
  push_cast
  rw [← h, ← h']
  ring

theorem normValue_square (t k : ℕ) : NormValue t (k ^ 2) :=
  ⟨k, 0, by push_cast; ring⟩

/-- An element of order three gives a square root of `-3`. -/
theorem split_three {p : ℕ} (hp : p.Prime) (h : p % 3 = 1) : Split 3 p := by
  have := Fact.mk hp
  have hc : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hc
  have h₁ : (g : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
  have h₂ : (g : ZMod p) ≠ 1 := by
    intro e
    rw [Units.ext (e.trans Units.val_one.symm), orderOf_one] at hg
    exact absurd hg (by decide)
  have h₃ : (g : ZMod p) ^ 2 + g + 1 = 0 := by
    have e : ((g : ZMod p) - 1) * ((g : ZMod p) ^ 2 + g + 1) = 0 := by linear_combination h₁
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h₂)
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective (2 * (g : ZMod p) + 1)
  refine ⟨u, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hu]
  linear_combination 4 * h₃

/-- Primes congruent to one modulo three, by Legendre's theorem on conics. -/
theorem normValue_prime {p : ℕ} (hp : p.Prime) (h : p % 3 = 1) : NormValue 3 p := by
  obtain ⟨r, hr⟩ := split_three hp h
  have hns : ¬ IsSquare 3 := by
    rintro ⟨k, hk⟩
    have : k < 3 := by nlinarith
    interval_cases k <;> omega
  simpa only [NormValue, Nat.cast_one, one_mul] using
    conic_rat (a := 1) (b := 3) (c := p) one_pos (by decide) hp.pos
      (by rw [Nat.cast_one]; exact isCoprime_one_left)
      (by rw [Nat.cast_one]; exact isCoprime_one_left)
      ⟨-((p : ℤ) / 3), 1, by push_cast; omega⟩ (fun e => hns (by simpa using e.1)) 0 1 r
      (by simp) (by push_cast; omega) (by simpa using hr)

/-- Even valuations at the primes congruent to two modulo three suffice. -/
theorem normValue_of_even {m : ℕ} (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p m)) : NormValue 3 m := by
  have hprod : NormValue 3 (∏ p ∈ m.primeFactors, p ^ padicValNat p m) := by
    refine Finset.prod_induction _ (NormValue 3) (fun _ _ => NormValue.mul)
      ⟨1, 0, by norm_num⟩ fun p hp => ?_
    have hp := Nat.prime_of_mem_primeFactors hp
    rcases Nat.even_or_odd' (padicValNat p m) with ⟨k, hk | hk⟩
    · rw [hk, mul_comm, pow_mul]
      exact normValue_square 3 _
    rw [hk, pow_succ, mul_comm 2 k, pow_mul]
    refine (normValue_square 3 _).mul ?_
    have h₃ : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h₃ with h₃ | h₃ | h₃
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h₃)
      exact ⟨0, 1, by norm_num⟩
    · exact normValue_prime hp h₃
    · have := h p hp h₃
      rw [Nat.even_iff] at this
      omega
  have e : ∏ p ∈ m.primeFactors, p ^ padicValNat p m = m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]
  rwa [e] at hprod

/-! ## Twice odd squared lengths -/

theorem odd_prime_val_double {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hm : m ≠ 0) :
    padicValNat p (2 * m) = padicValNat p m := by
  have := Fact.mk hp
  rw [padicValNat.mul two_ne_zero hm, padicValNat.eq_zero_of_not_dvd, zero_add]
  intro h
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h] at ho
  exact absurd ho (by decide)

/-- Outside `InT` half of `t` is a value of the norm form. -/
theorem normValue_half {t : ℕ} (ht : t % 4 = 2) (h : ¬ InT t) : NormValue 3 (t / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = 2 * m := ⟨t / 2, by omega⟩
  have hm : m ≠ 0 := by omega
  rw [Nat.mul_div_cancel_left m two_pos]
  refine normValue_of_even hm fun p hp h₃ => ?_
  rcases hp.eq_two_or_odd' with rfl | ho
  · rw [padicValNat.eq_zero_of_not_dvd (by omega)]
    exact Even.zero
  by_contra hv
  refine h ⟨ht, p, hp, ho, h₃, ?_⟩
  rwa [odd_prime_val_double hp ho hm, ← Nat.not_even_iff_odd]

/-- The vectors `u`, `v`, `-(u + v)` are cyclic permutations of each other in `x + y + z = 0`. -/
theorem triangle_of_normValue {m : ℕ} (hm : 0 < m) (h : NormValue 3 m) :
    ∃ x y z : Point, (graph (2 * m)).Adj x y ∧ (graph (2 * m)).Adj y z ∧
      (graph (2 * m)).Adj z x := by
  obtain ⟨x, y, h⟩ := h
  push_cast at h
  have ht : 0 < 2 * m := by omega
  refine ⟨0, ![x - y, 2 * y, -x - y], ![-2 * y, x + y, -x + y], ⟨ht, ?_⟩, ⟨ht, ?_⟩, ⟨ht, ?_⟩⟩ <;>
  · simp [sq, dot, Fin.sum_univ_succ]
    linear_combination 2 * h

/-- Sufficient half of the triangle criterion (Noble, Theorem 6). -/
theorem triangle_of_not_inT {t : ℕ} (ht : t % 4 = 2) (h : ¬ InT t) :
    ∃ x y z : Point, (graph t).Adj x y ∧ (graph t).Adj y z ∧ (graph t).Adj z x := by
  have := triangle_of_normValue (by omega) (normValue_half ht h)
  rwa [show 2 * (t / 2) = t by omega] at this

theorem oddGirth_of_not_inT {t : ℕ} (ht : t % 4 = 2) (h : ¬ InT t) : oddGirth (graph t) = 3 :=
  oddGirth_eq_three_iff.mpr (triangle_of_not_inT ht h)

/-- Both halves of the triangle criterion at twice odd squared lengths. -/
theorem oddGirth_eq_three_iff_not_inT {t : ℕ} (ht : t % 4 = 2) :
    oddGirth (graph t) = 3 ↔ ¬ InT t :=
  ⟨fun h hT => triangle_free hT (oddGirth_eq_three_iff.mp h), oddGirth_of_not_inT ht⟩

/-- All lengths from three on. -/
theorem lengths_of_not_inT {t n : ℕ} (ht : t % 4 = 2) (h : ¬ InT t) :
    HasInducedCycle (graph t) n ↔ 3 ≤ n := by
  refine ⟨fun hc => hc.1, fun hn => ?_⟩
  obtain ⟨x, y, z, h₁, h₂, h₃⟩ := triangle_of_not_inT ht h
  rw [graph_eq] at h₁ h₂ h₃ ⊢
  exact all_of_triangle le_rfl h₁ h₂ h₃ hn

/-! ## Odd denominators -/

theorem square_residue (x : ℤ) : x % 2 = 0 ∧ x ^ 2 % 4 = 0 ∨ x % 2 = 1 ∧ x ^ 2 % 8 = 1 := by
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
  · exact .inl ⟨by omega, by ring_nf; omega⟩
  obtain ⟨l, hl⟩ := Int.even_mul_succ_self k
  have e : (2 * k + 1) ^ 2 = 8 * l + 1 := by linear_combination 4 * hl
  exact .inr ⟨by omega, by omega⟩

/-- A rational vector whose squared length is an integer has coordinates with odd denominators. -/
theorem odd_multiple {v : Point} {t : ℤ} (h : sq v = t) :
    ∃ (D : ℤ) (a : Fin 3 → ℤ), D % 2 = 1 ∧ (∀ i, (D : ℚ) * v i = a i) ∧
      a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = D ^ 2 * t := by
  have hs : ∀ (D : ℤ) (a : Fin 3 → ℤ), (∀ i, (D : ℚ) * v i = a i) →
      a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = D ^ 2 * t := by
    intro D a ha
    have e : (a 0 : ℚ) ^ 2 + (a 1 : ℚ) ^ 2 + (a 2 : ℚ) ^ 2 = (D : ℚ) ^ 2 * t := by
      rw [← h, ← ha 0, ← ha 1, ← ha 2]
      simp [sq, dot, Fin.sum_univ_succ]
      ring
    exact_mod_cast e
  suffices key : ∀ n : ℕ, 0 < n → ∀ a : Fin 3 → ℤ, (∀ i, ((n : ℤ) : ℚ) * v i = a i) →
      ∃ (D : ℤ) (a : Fin 3 → ℤ), D % 2 = 1 ∧ ∀ i, (D : ℚ) * v i = a i by
    obtain ⟨D, a, hD, ha⟩ := key ((v 0).den * (v 1).den * (v 2).den) (by positivity)
      ![(v 0).num * (v 1).den * (v 2).den, (v 1).num * (v 0).den * (v 2).den,
        (v 2).num * (v 0).den * (v 1).den] (by
          have e (q : ℚ) : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
          intro i
          fin_cases i <;> simp <;> [rw [e (v 0)]; rw [e (v 1)]; rw [e (v 2)]] <;> ring)
    exact ⟨D, a, hD, ha, hs D a ha⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a ha
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · have e := hs _ a ha
      have e' : ((n : ℤ)) ^ 2 * t = 4 * (k ^ 2 * t) := by rw [hk]; push_cast; ring
      rw [e'] at e
      have hd : ∀ i, ∃ b, a i = 2 * b := by
        have h₀ := square_residue (a 0)
        have h₁ := square_residue (a 1)
        have h₂ := square_residue (a 2)
        intro i
        refine ⟨a i / 2, ?_⟩
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
      choose b hb using hd
      refine ih k (by omega) (by omega) b fun i => ?_
      have := ha i
      rw [hb i, hk] at this
      push_cast at this ⊢
      linarith
    · exact ⟨n, a, by omega, ha⟩

/-! ## Odd squared lengths -/

/-- An odd multiple of `v` is integral, with coordinate sum of the parity of `n`. -/
def Parity (v : Point) (n : ℕ) : Prop :=
  ∃ (D : ℤ) (a : Fin 3 → ℤ), D % 2 = 1 ∧ (∀ i, (D : ℚ) * v i = a i) ∧
    (a 0 + a 1 + a 2) % 2 = (n : ℤ) % 2

theorem Parity.add {v w : Point} {n m : ℕ} (hv : Parity v n) (hw : Parity w m) :
    Parity (v + w) (n + m) := by
  obtain ⟨D, a, hD, ha, hs⟩ := hv
  obtain ⟨E, b, hE, hb, hr⟩ := hw
  obtain ⟨d, rfl⟩ : ∃ d, D = 2 * d + 1 := ⟨D / 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, E = 2 * e + 1 := ⟨E / 2, by omega⟩
  refine ⟨(2 * d + 1) * (2 * e + 1), fun i => (2 * e + 1) * a i + (2 * d + 1) * b i, ?_, ?_, ?_⟩
  · have : (2 * d + 1) * (2 * e + 1) = 2 * (2 * d * e + d + e) + 1 := by ring
    omega
  · intro i
    push_cast
    rw [← ha i, ← hb i, Pi.add_apply]
    push_cast
    ring
  · have : (2 * e + 1) * a 0 + (2 * d + 1) * b 0 + ((2 * e + 1) * a 1 + (2 * d + 1) * b 1) +
        ((2 * e + 1) * a 2 + (2 * d + 1) * b 2) = (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) +
        2 * (e * (a 0 + a 1 + a 2) + d * (b 0 + b 1 + b 2)) := by ring
    push_cast
    omega

theorem edge_parity {t : ℕ} (ht : t % 2 = 1) {x y : Point} (h : (graph t).Adj x y) :
    Parity (x - y) 1 := by
  obtain ⟨D, a, hD, ha, hs⟩ := odd_multiple (t := t) (h.2.trans (by push_cast; rfl))
  refine ⟨D, a, hD, ha, ?_⟩
  have h₀ := square_residue (a 0)
  have h₁ := square_residue (a 1)
  have h₂ := square_residue (a 2)
  have h₃ := square_residue D
  have e : D ^ 2 * (t : ℤ) % 2 = 1 := by
    rw [Int.mul_emod, show D ^ 2 % 2 = 1 by omega, show (t : ℤ) % 2 = 1 by omega]
    rfl
  push_cast
  omega

theorem walk_parity {t : ℕ} (ht : t % 2 = 1) {x y : Point} (w : (graph t).Walk x y) :
    Parity (x - y) w.length := by
  induction w with
  | nil => exact ⟨1, 0, by norm_num, by simp, by simp⟩
  | cons h p ih =>
    rw [Walk.length_cons, add_comm, ← sub_add_sub_cancel]
    exact (edge_parity ht h).add ih

/-- At odd squared lengths there is no closed walk of odd length. -/
theorem oddGirth_of_odd {t : ℕ} (ht : Odd t) : oddGirth (graph t) = ⊤ := by
  rw [oddGirth_eq_top_iff, two_colorable_iff_forall_loop_even]
  intro x w
  obtain ⟨D, a, -, ha, hs⟩ := walk_parity (Nat.odd_iff.mp ht) w
  have h₀ : ∀ i, a i = 0 := fun i => by
    have := ha i
    rw [sub_self, Pi.zero_apply, mul_zero] at this
    exact_mod_cast this.symm
  rw [h₀, h₀, h₀] at hs
  rw [Nat.even_iff]
  omega

/-- At odd squared lengths two colours suffice. -/
theorem graph_colorable_two_of_odd {t : ℕ} (ht : Odd t) : (graph t).Colorable 2 :=
  oddGirth_eq_top_iff.mp (oddGirth_of_odd ht)

/-- Seven modulo eight is not a sum of three rational squares. -/
theorem no_edge_of_seven {t : ℕ} (ht : t % 8 = 7) (x y : Point) : ¬ (graph t).Adj x y := by
  intro h
  obtain ⟨D, a, hD, -, hs⟩ := odd_multiple (t := t) (h.2.trans (by push_cast; rfl))
  have h₀ := square_residue (a 0)
  have h₁ := square_residue (a 1)
  have h₂ := square_residue (a 2)
  have h₃ := square_residue D
  have e : D ^ 2 * (t : ℤ) % 8 = 7 := by
    rw [Int.mul_emod, show D ^ 2 % 8 = 1 by omega, show (t : ℤ) % 8 = 7 by omega]
    rfl
  omega

theorem graph_eq_bot_of_seven {t : ℕ} (ht : t % 8 = 7) : graph t = ⊥ := by
  ext x y
  simp [no_edge_of_seven ht x y]

/-- The realized squared lengths which are not divisible by four. -/
theorem edge_iff {t : ℕ} (h₄ : t % 4 ≠ 0) : (∃ x y, (graph t).Adj x y) ↔ t % 8 ≠ 7 :=
  ⟨fun ⟨x, y, h⟩ h₇ => no_edge_of_seven h₇ x y h, realized_of_residue h₄⟩

theorem no_lengths_of_seven {t n : ℕ} (ht : t % 8 = 7) : ¬ HasInducedCycle (graph t) n := by
  rintro ⟨hn, P, -, hP⟩
  exact no_edge_of_seven ht (P ⟨0, by omega⟩) (P ⟨1, by omega⟩)
    ((hP _ _).mpr (.inl (Nat.mod_eq_of_lt (show 0 + 1 < n by omega))))

/-- Odd squared lengths other than seven modulo eight: the even lengths from four on. -/
theorem lengths_of_odd {t n : ℕ} (ht : Odd t) (h₇ : t % 8 ≠ 7) :
    HasInducedCycle (graph t) n ↔ 4 ≤ n ∧ Even n := by
  have h₄ : t % 4 ≠ 0 := by rw [Nat.odd_iff] at ht; omega
  refine ⟨fun h => ?_, fun h => even_of_residue h₄ h₇ h.1 h.2⟩
  have he : Even n := by
    by_contra ho
    have := oddGirth_le_of_induced h (Nat.not_even_iff_odd.mp ho)
    rw [oddGirth_of_odd ht] at this
    exact absurd this (by simp)
  have := h.1
  refine ⟨?_, he⟩
  rw [Nat.even_iff] at he
  omega

/-! ## An odd closed walk at twice odd squared lengths -/

/-- From every point there is a walk of length `n` with total displacement `v`. -/
def Steps (t : ℕ) (v : Point) (n : ℕ) : Prop :=
  ∀ x : Point, ∃ w : (graph t).Walk x (x + v), w.length = n

theorem Steps.single {t : ℕ} (ht : 0 < t) {v : Point} (h : sq v = t) : Steps t v 1 := by
  intro x
  have e : (graph t).Adj x (x + v) := by
    refine ⟨ht, ?_⟩
    rw [← h]
    simp [sq, dot]
  exact ⟨.cons e .nil, rfl⟩

theorem Steps.add {t : ℕ} {u v : Point} {n m : ℕ} (hu : Steps t u n) (hv : Steps t v m) :
    Steps t (u + v) (n + m) := by
  intro x
  obtain ⟨p, hp⟩ := hu x
  obtain ⟨q, hq⟩ := hv (x + u)
  exact ⟨(p.append q).copy rfl (add_assoc x u v), by
    rw [Walk.length_copy, Walk.length_append, hp, hq]⟩

theorem Steps.nsmul {t : ℕ} {v : Point} {n : ℕ} (h : Steps t v n) (k : ℕ) :
    Steps t (k • v) (k * n) := by
  induction k with
  | zero => exact fun x => ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | succ k ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact ih.add h

/-- Take an edge vector `v`, its cyclic permutation `u` and the reflection `y` of `u` in the line
of `v`. Then `y + u` is a multiple of `v` by a quotient of odd numbers. -/
theorem oddGirth_ne_top {t : ℕ} (ht : t % 4 = 2) : oddGirth (graph t) ≠ ⊤ := by
  obtain ⟨x, y, hxy⟩ := realized_of_residue (t := t) (by omega) (by omega)
  have ht₀ := hxy.1
  have hv := hxy.2
  generalize x - y = v at hv
  obtain ⟨D, a, hD, ha, hs⟩ := odd_multiple (t := t) (hv.trans (by push_cast; rfl))
  obtain ⟨m, rfl⟩ : ∃ m, t = 2 * m := ⟨t / 2, by omega⟩
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hD₀ : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = a 0 * a 1 + a 1 * a 2 + a 2 * a 0 := ⟨_, rfl⟩
  have hD' := square_residue D
  have hk₂ : k % 2 = 1 := by
    have h₀ := square_residue (a 0)
    have h₁ := square_residue (a 1)
    have h₂ := square_residue (a 2)
    have h₃ := square_residue (a 0 + a 1 + a 2)
    have e : (a 0 + a 1 + a 2) ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + 2 * k := by rw [hk]; ring
    have e' : D ^ 2 * ((2 * m : ℕ) : ℤ) % 4 = 2 := by
      rw [Int.mul_emod, show D ^ 2 % 4 = 1 by omega, show ((2 * m : ℕ) : ℤ) % 4 = 2 by omega]
      rfl
    omega
  let u : Point := ![v 2, v 0, v 1]
  let r : ℚ := k / (D ^ 2 * m)
  have hv' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 2 * m := by
    simp [sq, dot, Fin.sum_univ_succ] at hv
    linear_combination hv
  have hr : r * m = v 0 * v 1 + v 1 * v 2 + v 2 * v 0 := by
    have e : (k : ℚ) = D ^ 2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 0) := by
      rw [hk]
      push_cast
      rw [← ha 0, ← ha 1, ← ha 2]
      ring
    simp only [r]
    rw [e]
    field_simp
  have hu : sq u = (2 * m : ℕ) := by
    simp [u, sq, dot, Fin.sum_univ_succ]
    linear_combination hv'
  have hy : sq (r • v - u) = (2 * m : ℕ) := by
    simp [u, sq, dot, Fin.sum_univ_succ]
    linear_combination (r ^ 2 + 1) * hv' + 2 * r * hr
  have h₁ := ((Steps.single ht₀ hy).add (Steps.single ht₀ hu)).nsmul (D.natAbs ^ 2 * m)
  have e₁ : (D.natAbs ^ 2 * m) • (r • v - u + u) = (k : ℚ) • v := by
    have e : ((D.natAbs ^ 2 * m : ℕ) : ℚ) * r = k := by
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      simp only [r]
      field_simp
    rw [sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, e]
  rw [e₁] at h₁
  have h₂ : Steps (2 * m) (-((k : ℚ) • v)) k.natAbs := by
    rcases Int.natAbs_eq k with e | e
    · have hn : sq (-v) = (2 * m : ℕ) := by rw [← hv]; simp [sq, dot]
      have := (Steps.single ht₀ hn).nsmul k.natAbs
      rw [mul_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_neg] at this
      have hc : (k : ℚ) = (k.natAbs : ℚ) :=
        (congrArg (Int.cast : ℤ → ℚ) e).trans (Int.cast_natCast _)
      rwa [hc]
    · have := (Steps.single ht₀ hv).nsmul k.natAbs
      rw [mul_one, ← Nat.cast_smul_eq_nsmul ℚ, ← neg_neg ((k.natAbs : ℚ) • v), ← neg_smul] at this
      have hc : (k : ℚ) = -(k.natAbs : ℚ) :=
        (congrArg (Int.cast : ℤ → ℚ) e).trans (by rw [Int.cast_neg, Int.cast_natCast])
      rwa [hc]
  obtain ⟨w, hw⟩ := (h₁.add h₂) 0
  intro htop
  have := oddGirth_le_of_closed_walk (w.copy rfl (by simp)) (by
    rw [Walk.length_copy, hw, Nat.odd_iff]
    omega)
  rw [htop] at this
  exact absurd this (by simp)

/-- For squared lengths not divisible by four: bipartite exactly at the odd ones. -/
theorem graph_colorable_two_iff {t : ℕ} (h₄ : t % 4 ≠ 0) : (graph t).Colorable 2 ↔ Odd t := by
  refine ⟨fun h => ?_, graph_colorable_two_of_odd⟩
  by_contra ho
  rw [Nat.odd_iff] at ho
  exact oddGirth_ne_top (by omega) (oddGirth_eq_top_iff.mpr h)

end RationalPentagons
