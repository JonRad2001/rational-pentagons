import ShortCycles

/-!
# Rational pentagons and the two auxiliary conics

The classical Legendre congruences in `ShortCycles` suffice to realize
two projections in the same rational three-space. We avoid appealing to
classification of local quadratic spaces. This module does not assume
a theorem on simultaneous prime values.
-/

open UnitDistanceSpace
open scoped BigOperators NumberTheorySymbols

namespace RationalPentagons

/-- A square root of −t modulo n. -/
def Split (t n : ℕ) : Prop := ∃ r : ℤ, (n : ℤ) ∣ r ^ 2 + t

/-- A rational value of the binary form X² + tY². -/
def NormValue (t n : ℕ) : Prop :=
  ∃ x y : ℚ, x ^ 2 + (t : ℚ) * y ^ 2 = n

theorem small_jacobi {m : ℕ} (hm : Odd m) {u : ℤ} (hu : 4 * u.natAbs ∣ 8) :
    J(u | m) = J(u | m % 8) := by
  have h : Odd (m % 8) := hm.mod_even (by decide)
  rw [jacobiSym.mod_right u hm, jacobiSym.mod_right u h]
  rw [Nat.mod_mod_of_dvd _ hu]

theorem nonsquare {t : ℕ} (ht : t % 4 = 2) : ¬ IsSquare t := by
  rintro ⟨k, rfl⟩
  rw [Nat.mul_mod] at ht
  have hx := Nat.mod_lt k (by decide : 0 < 4)
  interval_cases k % 4 <;> norm_num at ht

theorem Split.mul {t a b : ℕ} (ha : Split t a) (hb : Split t b)
    (h : IsCoprime (a : ℤ) b) : Split t (a * b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨r, hr, hs⟩ := crtZ h u v
  refine ⟨r, ?_⟩
  rw [Nat.cast_mul]
  apply h.mul_dvd
  · have h₁ := (Int.modEq_iff_dvd.mpr hr).pow 2
    convert (Int.modEq_iff_dvd.mp h₁).add hu using 1
    ring
  have h₂ := (Int.modEq_iff_dvd.mpr hs).pow 2
  convert (Int.modEq_iff_dvd.mp h₂).add hv using 1
  ring

/-- Legendre's criterion over the integers, with the denominator divided out. -/
theorem conic_rat {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : IsCoprime (a : ℤ) b) (hac : IsCoprime (a : ℤ) c) (hbc : IsCoprime (b : ℤ) c)
    (hns : ¬ (IsSquare (a * b) ∧ IsSquare (a * c) ∧ IsSquare (b * c))) (r s u : ℤ)
    (h1 : (a : ℤ) ∣ b * r ^ 2 - c) (h2 : (b : ℤ) ∣ c * s ^ 2 - a) (h3 : (c : ℤ) ∣ a * u ^ 2 + b) :
    ∃ x y : ℚ, (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = c := by
  obtain ⟨x, y, z, hne, h⟩ := legendre_conic ha hb hc hab hac hbc hns r s u h1 h2 h3
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num at h
    rcases hne with hx | hy | h0 <;> first | exact h0 rfl | exact (ne_of_gt (by positivity)) h
  refine ⟨x / (z : ℚ), y / (z : ℚ), ?_⟩
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  field_simp
  rw [mul_comm _ (c : ℚ)]
  exact_mod_cast h

/-- A global representation from two elementary congruences. -/
theorem norm_of_roots {t n : ℕ} (ht : t % 4 = 2) (hn : 0 < n)
    (hs : Split t n) (s : ℤ) (hr : (t : ℤ) ∣ n * s ^ 2 - 1) :
    NormValue t n := by
  obtain ⟨r, hr'⟩ := hs
  obtain ⟨k, hk⟩ := hr
  have hco : IsCoprime (t : ℤ) n := ⟨-k, s ^ 2, by linear_combination hk⟩
  simpa only [NormValue, Nat.cast_one, one_mul] using
    conic_rat (a := 1) (b := t) (c := n) one_pos (by omega) hn
      (by rw [Nat.cast_one]; exact isCoprime_one_left)
      (by rw [Nat.cast_one]; exact isCoprime_one_left) hco (fun h => nonsquare ht (by simpa using h.1)) 0 s r
      (by simp) (by simp [hk]) (by simpa using hr')

/-- The two pairs of coefficients needed for the orthogonal frame. -/
def Axis (t p : ℕ) : Prop :=
  ∃ α β r s : ℚ, α ^ 2 + β ^ 2 = p ∧ (p : ℚ) * r ^ 2 + s ^ 2 = t

theorem axis_of_prime {t p : ℕ} (ht : t % 4 = 2) (hp : p.Prime)
    (h4 : p % 4 = 1) (hd : (t : ℤ) ∣ (p : ℤ) + 1)
    (hj : jacobiSym t p = 1) : Axis t p := by
  obtain ⟨α, β, hαβ⟩ := two_squares_of_prime hp h4 (Or.inl rfl)
  obtain ⟨u, hu⟩ := exists_sqrt hp hj
  obtain ⟨k, hk⟩ := hd
  have hco : IsCoprime (p : ℤ) t := ⟨-1, k, by linear_combination -hk⟩
  obtain ⟨r, s, h⟩ := conic_rat (a := p) (b := 1) (c := t) hp.pos one_pos (by omega)
    (by rw [Nat.cast_one]; exact isCoprime_one_right) hco
    (by rw [Nat.cast_one]; exact isCoprime_one_left)
    (fun h => nonsquare ht (by simpa using h.2.2)) u 0 1 (by simpa using hu)
    (by simp) (by simp [hk])
  refine ⟨α, β, r, s, ?_, by simpa using h⟩
  exact_mod_cast (show α ^ 2 + β ^ 2 = (p : ℤ) by simpa using hαβ)

/-- Choose a prime larger than any prescribed data by Dirichlet's theorem. -/
theorem auxiliary {m : ℕ} (hm : Odd m) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ (↑(2 * m : ℕ) : ℤ) ∣ (p : ℤ) + 1 ∧
      Split (2 * m) p ∧ Axis (2 * m) p := by
  obtain ⟨p, hp, hb, h4, hd, hj⟩ :=
    exists_prime_even hm (u := -1) isCoprime_one_left.neg_left B
  have hd' : (↑(2 * m : ℕ) : ℤ) ∣ (p : ℤ) + 1 := by
    have h2m : IsCoprime (2 : ℤ) m := by
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hm)
    push_cast
    exact h2m.mul_dvd (by omega) (by simpa using hd)
  have hmod : 2 * m % 4 = 2 := by rw [Nat.odd_iff] at hm; omega
  refine ⟨p, hp, hb, hd', ?_, axis_of_prime hmod hp h4 hd' (by push_cast; exact hj)⟩
  obtain ⟨u, hu⟩ := exists_sqrt hp ((jac_neg_one h4 _).trans hj)
  exact ⟨u, by simpa using hu⟩

/-- Negating the residue by the auxiliary prime converts both projections
into norms for the *same* orthogonal frame. -/
theorem projection_norm {t p H : ℕ} (ht : t % 4 = 2)
    (hp : p.Prime) (hH : 0 < H) (hlt : H < p)
    (hd : (t : ℤ) ∣ (p : ℤ) + 1) (hs : Split t p) (h : Split t H)
    (s : ℤ) (hr : (t : ℤ) ∣ H * s ^ 2 + 1) : NormValue t (p * H) := by
  have hc : IsCoprime (p : ℤ) H := by
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr
      (fun h => hlt.not_ge (Nat.le_of_dvd hH h)))
  apply norm_of_roots ht (Nat.mul_pos hp.pos hH) (hs.mul h hc) s
  obtain ⟨k, hk⟩ := hd
  obtain ⟨l, hl⟩ := hr
  push_cast
  exact ⟨k * H * s ^ 2 - l, by linear_combination H * s ^ 2 * hk - hl⟩

abbrev Point := Fin 3 → ℚ

def dot (u v : Point) : ℚ := ∑ i, u i * v i

def sq (u : Point) : ℚ := dot u u

/-- Two rational pairs sharing the same axis. -/
def Projections (t : ℕ) (x y : ℚ) : Prop :=
  ∃ e u v : Point, sq e = t ∧ dot e u = 0 ∧ dot e v = 0 ∧
    sq u = (t : ℚ) * (1 - x ^ 2) ∧ sq v = (t : ℚ) * (1 - y ^ 2)

def axisVector (α β r s : ℚ) : Point := ![r * α, r * β, s]

theorem axis_square {t p : ℕ} {α β r s : ℚ} (ha : α ^ 2 + β ^ 2 = p)
    (ht : (p : ℚ) * r ^ 2 + s ^ 2 = t) : sq (axisVector α β r s) = t := by
  simp [axisVector, sq, dot, Fin.sum_univ_succ]
  linear_combination r ^ 2 * ha + ht

/-- Coordinates in the orthogonal basis w = (−β,α,0), e × w. -/
def normal (α β r s p a b : ℚ) : Point :=
  ![-a * β - b * s * α, a * α - b * s * β, b * r * p]

theorem normal_dot {p α β : ℚ} (ha : α ^ 2 + β ^ 2 = p) (r s a b : ℚ) :
    dot (axisVector α β r s) (normal α β r s p a b) = 0 := by
  simp [axisVector, normal, dot, Fin.sum_univ_succ]
  linear_combination -b * r * s * ha

theorem normal_square {p t α β r s : ℚ} (ha : α ^ 2 + β ^ 2 = p)
    (ht : p * r ^ 2 + s ^ 2 = t) (a b : ℚ) :
    sq (normal α β r s p a b) = p * (a ^ 2 + t * b ^ 2) := by
  simp [normal, sq, dot, Fin.sum_univ_succ]
  linear_combination (a ^ 2 + b ^ 2 * s ^ 2) * ha + p * b ^ 2 * ht

theorem perpendicular {t p H : ℕ} {α β r s x z : ℚ} (hp : 0 < p) (hz : z ≠ 0)
    (ha : α ^ 2 + β ^ 2 = p) (ht : (p : ℚ) * r ^ 2 + s ^ 2 = t)
    (hx : z ^ 2 * (1 - x ^ 2) = H) (h : NormValue t (p * H)) :
    ∃ u : Point, dot (axisVector α β r s) u = 0 ∧ sq u = (t : ℚ) * (1 - x ^ 2) := by
  obtain ⟨a, b, hab⟩ := h
  let c := t * b / (p * z)
  let d := a / (p * z)
  refine ⟨normal α β r s p c d, normal_dot ha r s c d, ?_⟩
  rw [normal_square ha ht]
  dsimp [c, d]
  push_cast at hab
  field_simp
  linear_combination ↑t * hab - ↑p * ↑t * hx

/-- A simultaneous projection criterion without any theorem on prime patterns.
The two inverses modulo 2m need not be the same. -/
theorem projections_of_pair {m H L : ℕ} (hm : Odd m) {x y z w : ℚ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hx : z ^ 2 * (1 - x ^ 2) = H)
    (hy : w ^ 2 * (1 - y ^ 2) = L)
    (hH : 0 < H) (hL : 0 < L)
    (h₁ : Split (2 * m) H) (h₂ : Split (2 * m) L) (u v : ℤ)
    (hu : (↑(2 * m : ℕ) : ℤ) ∣ H * u ^ 2 + 1)
    (hv : (↑(2 * m : ℕ) : ℤ) ∣ L * v ^ 2 + 1) : Projections (2 * m) x y := by
  obtain ⟨p, hp, hb, hd, hs, α, β, r, s, ha, ht⟩ := auxiliary hm (H + L)
  have hmod : 2 * m % 4 = 2 := by rw [Nat.odd_iff] at hm; omega
  have h₃ := projection_norm hmod hp hH (by omega) hd hs h₁ u hu
  have h₄ := projection_norm hmod hp hL (by omega) hd hs h₂ v hv
  obtain ⟨a, ha₀, ha₁⟩ := perpendicular hp.pos hz ha ht hx h₃
  obtain ⟨b, hb₀, hb₁⟩ := perpendicular hp.pos hw ha ht hy h₄
  exact ⟨_, a, b, axis_square ha ht, ha₀, hb₀, ha₁, hb₁⟩

end RationalPentagons
