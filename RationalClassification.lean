/-
Normal form under scaling and the classification of all rational squared distances in dimension
three. Project initiated by Jonathan Radeck. Formal proofs and Lean text: Claude Opus 5.6 (AI).
The scaling isomorphism is taken from `ExceptionalSpectrum.lean`. The triangle criterion is
a known theorem: M. Noble, Isosceles triangles in Q^3, Integers 18 (2018), Article A9, Theorem 6.
Further sources are named in `RemainingCases.lean`.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/
import RemainingCases
import ExceptionalSpectrum

/-!
# The classification for every rational squared distance

* `normal_form`, `normal_form_unique`: a positive rational number is a rational square times
  exactly one squarefree natural number.
* `oddGirth_rat_top`, `oddGirth_rat_three`, `edge_rat`: unconditional criteria in terms of
  valuations, for every positive rational `t`.
* `oddGirth_rat_five`, `oddGirth_rat`, `lengths_rat`: the full classification. These theorems take
  the pentagon theorem `∀ s, InT s → oddGirth (graph s) = 5` as an explicit hypothesis. It is not
  proved in this file.
-/

open SimpleGraph UnitDistanceSpace InducedCycles

namespace RationalPentagons

/-! ## The odd girth under isomorphisms -/

theorem oddGirth_le_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    oddGirth H ≤ oddGirth G := by
  rw [le_oddGirth]
  intro v w _ ho
  have := oddGirth_le_of_closed_walk (w.map f) (by rwa [Walk.length_map])
  rwa [Walk.length_map] at this

theorem oddGirth_scale {K : Type*} [Field K] {d : ℕ} (t a : K) (ha : a ≠ 0) :
    oddGirth (distanceGraph K d (a ^ 2 * t)) = oddGirth (distanceGraph K d t) :=
  le_antisymm (oddGirth_le_of_hom (scaleIso t a ha).toHom)
    (oddGirth_le_of_hom (scaleIso t a ha).symm.toHom)

theorem edge_scale {K : Type*} [Field K] {d : ℕ} (t a : K) (ha : a ≠ 0) :
    (∃ x y, (distanceGraph K d (a ^ 2 * t)).Adj x y) ↔ ∃ x y, (distanceGraph K d t).Adj x y := by
  let e := scaleIso (d := d) t a ha
  exact ⟨fun ⟨x, y, h⟩ => ⟨e.symm x, e.symm y, e.symm.map_rel_iff.mpr h⟩,
    fun ⟨x, y, h⟩ => ⟨e x, e y, e.map_rel_iff.mpr h⟩⟩

/-! ## The normal form -/

/-- Every positive rational number is a rational square times a squarefree natural number. -/
theorem normal_form {t : ℚ} (ht : 0 < t) :
    ∃ (s : ℕ) (a : ℚ), Squarefree s ∧ 0 < a ∧ t = a ^ 2 * s := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t.num = n := ⟨t.num.toNat, by
    have := Rat.num_pos.mpr ht
    omega⟩
  obtain ⟨s, b, h, hs⟩ := Nat.sq_mul_squarefree (n * t.den)
  have hn₀ : n ≠ 0 := by
    rintro rfl
    have := Rat.num_pos.mpr ht
    omega
  have hb : b ≠ 0 := by
    rintro rfl
    have := Nat.mul_ne_zero hn₀ t.den_ne_zero
    rw [← h] at this
    simp at this
  have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  refine ⟨s, b / t.den, hs, by positivity, ?_⟩
  have h' : (b : ℚ) ^ 2 * s = n * t.den := by exact_mod_cast h
  have e : t * t.den = n := by rw [Rat.mul_den_eq_num, hn]; rfl
  rw [div_pow, div_mul_eq_mul_div, h', ← e]
  field_simp

theorem squarefree_mod_four {s : ℕ} (hs : Squarefree s) : s % 4 ≠ 0 := by
  intro h
  exact absurd (Nat.isUnit_iff.mp (hs 2 (by omega))) (by decide)

/-- The valuations of `t` have the parity of those of its squarefree part. -/
theorem odd_val_iff {t a : ℚ} {s p : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hs : s ≠ 0)
    (h : t = a ^ 2 * s) : Odd (padicValRat p t) ↔ Odd (padicValNat p s) := by
  have := Fact.mk hp
  rw [h, padicValRat.mul (pow_ne_zero 2 ha) (by exact_mod_cast hs), padicValRat.pow,
    padicValRat.of_nat, Int.odd_add, ← Int.not_even_iff_odd, ← Nat.not_even_iff_odd,
    Int.even_coe_nat]
  simp

theorem odd_val_two {s : ℕ} (hs : s % 4 ≠ 0) : Odd (padicValNat 2 s) ↔ s % 4 = 2 := by
  constructor
  · intro h
    by_contra h₂
    rw [padicValNat.eq_zero_of_not_dvd (by omega)] at h
    exact absurd h (by decide)
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
    rw [padicValNat.mul two_ne_zero (by omega), padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd (n := m) (by omega)]
    exact odd_one

/-- The squarefree part is determined by `t`. -/
theorem normal_form_unique {s r : ℕ} {a b : ℚ} (hs : Squarefree s) (hr : Squarefree r)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a ^ 2 * s = b ^ 2 * r) : s = r := by
  refine Nat.eq_of_factorization_eq hs.ne_zero hr.ne_zero fun p => ?_
  by_cases hp : p.Prime
  · have h₁ := (Nat.squarefree_iff_factorization_le_one hs.ne_zero).mp hs p
    have h₂ := (Nat.squarefree_iff_factorization_le_one hr.ne_zero).mp hr p
    have e := (odd_val_iff hp ha hs.ne_zero rfl).symm.trans (odd_val_iff hp hb hr.ne_zero h)
    rw [← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp, Nat.odd_iff, Nat.odd_iff] at e
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ## Unconditional criteria -/

/-- `t` is a rational square times a natural number congruent to seven modulo eight. -/
def SevenClass (t : ℚ) : Prop := ∃ (a : ℚ) (s : ℕ), a ≠ 0 ∧ s % 8 = 7 ∧ t = a ^ 2 * s

/-- An odd prime congruent to two modulo three has odd valuation at `t`. -/
def OddInert (t : ℚ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ Odd p ∧ p % 3 = 2 ∧ Odd (padicValRat p t)

theorem oddInert_iff {t a : ℚ} {s : ℕ} (ha : a ≠ 0) (hs : s % 4 = 2) (h : t = a ^ 2 * s) :
    OddInert t ↔ InT s := by
  have hs₀ : s ≠ 0 := by omega
  constructor
  · rintro ⟨p, hp, ho, h₃, hv⟩
    exact ⟨hs, p, hp, ho, h₃, (odd_val_iff hp ha hs₀ h).mp hv⟩
  · rintro ⟨-, p, hp, ho, h₃, hv⟩
    exact ⟨p, hp, ho, h₃, (odd_val_iff hp ha hs₀ h).mpr hv⟩

/-- Reduction to `graph s` with `s` squarefree. -/
theorem reduce_to_squarefree {t : ℚ} (ht : 0 < t) : ∃ (s : ℕ) (a : ℚ),
    Squarefree s ∧ a ≠ 0 ∧ t = a ^ 2 * s ∧
    oddGirth (distanceGraph ℚ 3 t) = oddGirth (graph s) ∧
    ((∃ x y, (distanceGraph ℚ 3 t).Adj x y) ↔ ∃ x y, (graph s).Adj x y) ∧
    ∀ n, HasInducedCycle (distanceGraph ℚ 3 t) n ↔ HasInducedCycle (graph s) n := by
  obtain ⟨s, a, hs, ha, rfl⟩ := normal_form ht
  refine ⟨s, a, hs, ha.ne', rfl, ?_, ?_, fun n => ?_⟩ <;> rw [graph_eq]
  · exact oddGirth_scale _ a ha.ne'
  · exact edge_scale _ a ha.ne'
  · exact scale_induced _ a ha.ne'

/-- Odd valuation at two means twice odd squarefree part. -/
theorem odd_val_two_iff {t a : ℚ} {s : ℕ} (hs : Squarefree s) (ha : a ≠ 0) (h : t = a ^ 2 * s) :
    Odd (padicValRat 2 t) ↔ s % 4 = 2 :=
  (odd_val_iff Nat.prime_two ha hs.ne_zero h).trans (odd_val_two (squarefree_mod_four hs))

/-- The graph is bipartite exactly for an even valuation at two. -/
theorem oddGirth_rat_top {t : ℚ} (ht : 0 < t) :
    oddGirth (distanceGraph ℚ 3 t) = ⊤ ↔ Even (padicValRat 2 t) := by
  obtain ⟨s, a, hs, ha, h, hg, -, -⟩ := reduce_to_squarefree ht
  have h₄ := squarefree_mod_four hs
  rw [hg, oddGirth_eq_top_iff, graph_colorable_two_iff h₄, ← Int.not_odd_iff_even,
    odd_val_two_iff hs ha h, Nat.odd_iff]
  omega

/-- Two colours suffice exactly for an even valuation at two. -/
theorem colorable_two_rat {t : ℚ} (ht : 0 < t) :
    (distanceGraph ℚ 3 t).Colorable 2 ↔ Even (padicValRat 2 t) :=
  oddGirth_eq_top_iff.symm.trans (oddGirth_rat_top ht)

/-- Noble's triangle criterion for every positive rational squared length. -/
theorem oddGirth_rat_three {t : ℚ} (ht : 0 < t) :
    oddGirth (distanceGraph ℚ 3 t) = 3 ↔ Odd (padicValRat 2 t) ∧ ¬ OddInert t := by
  obtain ⟨s, a, hs, ha, h, hg, -, -⟩ := reduce_to_squarefree ht
  have h₄ := squarefree_mod_four hs
  rw [hg, odd_val_two_iff hs ha h]
  by_cases h₂ : s % 4 = 2
  · rw [oddGirth_eq_three_iff_not_inT h₂, oddInert_iff ha h₂ h]
    exact (and_iff_right h₂).symm
  · rw [oddGirth_of_odd (by rw [Nat.odd_iff]; omega)]
    simp [h₂]

/-- The squared lengths in the class of seven modulo eight are exactly the missing ones. -/
theorem edge_rat {t : ℚ} (ht : 0 < t) :
    (∃ x y, (distanceGraph ℚ 3 t).Adj x y) ↔ ¬ SevenClass t := by
  constructor
  · rintro he ⟨a, s, ha, hs, rfl⟩
    rw [edge_scale _ a ha, ← graph_eq] at he
    obtain ⟨x, y, h⟩ := he
    exact no_edge_of_seven hs x y h
  · intro h₇
    obtain ⟨s, a, hs, ha, h, -, he, -⟩ := reduce_to_squarefree ht
    exact he.mpr ((edge_iff (squarefree_mod_four hs)).mpr fun e => h₇ ⟨a, s, ha, e, h⟩)

/-- Zero and negative numbers are not squared lengths of edges. -/
theorem no_edge_of_nonpos {t : ℚ} (ht : t ≤ 0) (x y : Fin 3 → ℚ) :
    ¬ (distanceGraph ℚ 3 t).Adj x y := by
  rintro ⟨hne, h⟩
  have h₀ : ∑ i, (x i - y i) ^ 2 = 0 :=
    le_antisymm (h.trans_le ht) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  refine hne (funext fun i => sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ?_))
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h₀ i (Finset.mem_univ i)

/-- Class of seven modulo eight: no induced cycle. -/
theorem lengths_rat_seven {t : ℚ} (h : SevenClass t) (n : ℕ) :
    ¬ HasInducedCycle (distanceGraph ℚ 3 t) n := by
  obtain ⟨a, s, ha, hs, rfl⟩ := h
  rw [scale_induced _ a ha, ← graph_eq]
  exact no_lengths_of_seven hs

/-- Even valuation at two, realized: the even lengths from four on. -/
theorem lengths_rat_even {t : ℚ} (ht : 0 < t) (h₂ : Even (padicValRat 2 t))
    (h₇ : ¬ SevenClass t) (n : ℕ) :
    HasInducedCycle (distanceGraph ℚ 3 t) n ↔ 4 ≤ n ∧ Even n := by
  obtain ⟨s, a, hs, ha, h, -, -, hc⟩ := reduce_to_squarefree ht
  have h₄ := squarefree_mod_four hs
  rw [← Int.not_odd_iff_even, odd_val_two_iff hs ha h] at h₂
  rw [hc]
  exact lengths_of_odd (by rw [Nat.odd_iff]; omega) fun e => h₇ ⟨a, s, ha, e, h⟩

/-- With triangles: all lengths from three on. -/
theorem lengths_rat_three {t : ℚ} (ht : 0 < t) (h₂ : Odd (padicValRat 2 t))
    (h₃ : ¬ OddInert t) (n : ℕ) : HasInducedCycle (distanceGraph ℚ 3 t) n ↔ 3 ≤ n := by
  obtain ⟨s, a, hs, ha, h, -, -, hc⟩ := reduce_to_squarefree ht
  rw [odd_val_two_iff hs ha h] at h₂
  rw [oddInert_iff ha h₂ h] at h₃
  rw [hc]
  exact lengths_of_not_inT h₂ h₃

/-! ## The full classification, given the pentagon theorem -/

/-- The remaining class has odd girth five, given the pentagon theorem for `InT`. -/
theorem oddGirth_rat_five (pentagon : ∀ s : ℕ, InT s → oddGirth (graph s) = 5) {t : ℚ}
    (ht : 0 < t) :
    oddGirth (distanceGraph ℚ 3 t) = 5 ↔ Odd (padicValRat 2 t) ∧ OddInert t := by
  constructor
  · intro h
    have h₂ : Odd (padicValRat 2 t) := by
      rw [← Int.not_even_iff_odd, ← oddGirth_rat_top ht, h]
      decide
    refine ⟨h₂, by_contra fun h₃ => ?_⟩
    rw [(oddGirth_rat_three ht).mpr ⟨h₂, h₃⟩] at h
    exact absurd h (by decide)
  · rintro ⟨h₂, h₃⟩
    obtain ⟨s, a, hs, ha, h, hg, -, -⟩ := reduce_to_squarefree ht
    rw [odd_val_two_iff hs ha h] at h₂
    rw [hg]
    exact pentagon s ((oddInert_iff ha h₂ h).mp h₃)

open Classical in
/-- The odd girth for every positive rational squared length, given the pentagon theorem. -/
theorem oddGirth_rat (pentagon : ∀ s : ℕ, InT s → oddGirth (graph s) = 5) {t : ℚ} (ht : 0 < t) :
    oddGirth (distanceGraph ℚ 3 t) =
      if Even (padicValRat 2 t) then ⊤ else if OddInert t then 5 else 3 := by
  split_ifs with h₂ h₃
  · exact (oddGirth_rat_top ht).mpr h₂
  · exact (oddGirth_rat_five pentagon ht).mpr ⟨Int.not_even_iff_odd.mp h₂, h₃⟩
  · exact (oddGirth_rat_three ht).mpr ⟨Int.not_even_iff_odd.mp h₂, h₃⟩

open Classical in
/-- The lengths of the induced cycles for every positive rational squared length, given the
pentagon theorem. -/
theorem lengths_rat (pentagon : ∀ s : ℕ, InT s → oddGirth (graph s) = 5) {t : ℚ} (ht : 0 < t)
    (n : ℕ) : HasInducedCycle (distanceGraph ℚ 3 t) n ↔
      if SevenClass t then False
      else if Even (padicValRat 2 t) then 4 ≤ n ∧ Even n
      else if OddInert t then 4 ≤ n else 3 ≤ n := by
  split_ifs with h₇ h₂ h₃
  · exact iff_of_false (lengths_rat_seven h₇ n) id
  · exact lengths_rat_even ht h₂ h₇ n
  · obtain ⟨s, a, hs, ha, h, -, -, hc⟩ := reduce_to_squarefree ht
    rw [Int.not_even_iff_odd, odd_val_two_iff hs ha h] at h₂
    rw [hc]
    exact lengths_of_oddGirth_five (pentagon s ((oddInert_iff ha h₂ h).mp h₃))
  · exact lengths_rat_three ht (Int.not_even_iff_odd.mp h₂) h₃ n

end RationalPentagons
