import ProjectionConics

/-!
# Four split prime values

A congruence calculation for the four forms 3Z−2Y, Z+2Y, Z+Y and Z−Y.
The hypothesis in the main result of this module is a *single* simultaneous
prime instance. The transformation to a standard prime-pattern theorem is
handled separately.
-/

open UnitDistanceSpace
namespace RationalPentagons

open scoped NumberTheorySymbols

/-- Only four inverse residues are needed. -/
def tag (m p : ℕ) (u : ℤ) : Prop :=
  (if m % 4 = 3 ∧ p % 4 = 3 then -J(-2 | p) else J(-2 | p)) = J(u | m)

theorem split_of_tag {m p : ℕ} (hm : Odd m) (hp : p.Prime) (ho : Odd p) {u : ℤ}
    (hu : (m : ℤ) ∣ u * p - 1) (h : tag m p u) : Split (2 * m) p := by
  have hj : J(u | m) * J(p | m) = 1 := by
    rw [← jacobiSym.mul_left, jacobiSym.mod_left' (emod_eq_of_dvd_sub hu)]
    simp
  have hk : J(-(↑(2 * m : ℕ) : ℤ) | p) = 1 := by
    push_cast
    rw [← neg_mul, jacobiSym.mul_left, ← jacobiSym.quadratic_reciprocity_if
      (Nat.odd_iff.mp hm) (Nat.odd_iff.mp ho)]
    unfold tag at h
    rw [← h] at hj
    split_ifs at * <;> simpa using hj
  obtain ⟨r, hr⟩ := exists_sqrt hp hk
  exact ⟨r, by simpa using hr⟩

theorem small_jacobi {m : ℕ} (hm : Odd m) {u : ℤ} (hu : 4 * u.natAbs ∣ 8) :
    J(u | m) = J(u | m % 8) := by
  have h : Odd (m % 8) := hm.mod_even (by decide)
  rw [jacobiSym.mod_right u hm, jacobiSym.mod_right u h]
  rw [Nat.mod_mod_of_dvd _ hu]

theorem tag_mod {m p : ℕ} (hm : Odd m) (hp : Odd p) {u : ℤ} (hu : 4 * u.natAbs ∣ 8)
    (h : tag (m % 8) (p % 8) u) : tag m p u := by
  unfold tag at *
  rw [small_jacobi hp (u := -2) (by decide), small_jacobi hm hu]
  simpa only [Nat.mod_mod_of_dvd _ (show (4 : ℕ) ∣ 8 by decide)] using h

/-- Reciprocity table. The integers 1, −1, −2 and 2 will be the inverses of
the four forms modulo m. This finite check allows nonsquarefree m. -/
theorem four_tags {m A B C D : ℕ} (hm : Odd m) {Z Y i j : ℤ}
    (hz : Z = 1 + 8 * i) (hy : Y = 1 - m + 8 * j)
    (a : (A : ℤ) = 3 * Z - 2 * Y) (b : (B : ℤ) = Z + 2 * Y)
    (c : (C : ℤ) = Z + Y) (d : (D : ℤ) = Z - Y) :
    tag m A 1 ∧ tag m B (-1) ∧ tag m C (-2) ∧ tag m D 2 := by
  have h := Nat.odd_iff.mp hm
  have H : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  refine ⟨tag_mod hm (by rw [Nat.odd_iff]; omega) (by decide) ?_,
          tag_mod hm (by rw [Nat.odd_iff]; omega) (by decide) ?_,
          tag_mod hm (by rw [Nat.odd_iff]; omega) (by decide) ?_,
          tag_mod hm (by rw [Nat.odd_iff]; omega) (by decide) ?_⟩
  · rw [show A % 8 = (1 + 2 * (m % 8)) % 8 by omega]
    rcases H with e|e|e|e <;> norm_num [tag, e]
  · rw [show B % 8 = (19 - 2 * (m % 8)) % 8 by omega]
    rcases H with e|e|e|e <;> norm_num [tag, e]
  · rw [show C % 8 = (10 - m % 8) % 8 by omega]
    rcases H with e|e|e|e <;> norm_num [tag, e]
  · rw [show D % 8 = m % 8 by omega]
    rcases H with e|e|e|e <;> norm_num [tag, e]

/-- One simultaneous-prime instance and its CRT data. The variables Z,Y
can be signed because the cone conditions force both to be positive. -/
structure Pattern (m : ℕ) where
  Z : ℤ
  Y : ℤ
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  y_pos : 0 < Y
  cone : 4 * Y < Z
  z8 : (8 : ℤ) ∣ Z - 1
  y8 : (8 : ℤ) ∣ Y - (1 - m)
  zm : (m : ℤ) ∣ Z
  ym : (m : ℤ) ∣ 2 * Y + 1
  formA : (A : ℤ) = 3 * Z - 2 * Y
  formB : (B : ℤ) = Z + 2 * Y
  formC : (C : ℤ) = Z + Y
  formD : (D : ℤ) = Z - Y
  primeA : A.Prime
  primeB : B.Prime
  primeC : C.Prime
  primeD : D.Prime

theorem split_pair {t a b : ℕ} (pb : b.Prime) (ha : 0 < a) (hlt : a < b)
    (hb : Split t b) (h : Split t a) : Split t (b * a) := by
  apply hb.mul h
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr (pb.coprime_iff_not_dvd.mpr
    (fun h => hlt.not_ge (Nat.le_of_dvd ha h)))

theorem splitting {m : ℕ} (hm : Odd m) (P : Pattern m) :
    Split (2 * m) (P.A * P.B) ∧ Split (2 * m) (P.C * P.D) := by
  rcases P with ⟨Z,Y,A,B,C,D,hY,hZ,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩,a,b,c,d,p,q,r,s⟩
  obtain ⟨ta, tb, tc, td⟩ := four_tags hm (Z := Z) (Y := Y) (i := i) (j := j)
    (by omega) (by omega) a b c d
  have ho := Nat.odd_iff.mp hm
  change Split _ (A * B) ∧ Split _ (C * D)
  refine ⟨split_pair p q.pos (by omega) ?_ ?_, split_pair r s.pos (by omega) ?_ ?_⟩
  · exact split_of_tag hm p (by rw [Nat.odd_iff]; omega)
      ⟨3 * k - l, by linear_combination a + 3 * hk - hl⟩ ta
  · exact split_of_tag hm q (by rw [Nat.odd_iff]; omega)
      ⟨-k - l, by linear_combination -b - hk - hl⟩ tb
  · exact split_of_tag hm r (by rw [Nat.odd_iff]; omega)
      ⟨-2 * k - l, by linear_combination -2 * c - 2 * hk - hl⟩ tc
  · exact split_of_tag hm s (by rw [Nat.odd_iff]; omega)
      ⟨2 * k - l, by linear_combination 2 * d + 2 * hk - hl⟩ td

theorem odd_mod_double {m n : ℕ} (hm : Odd m) (hn : Odd n) {s : ℤ} (hs : Odd s)
    (h : (m : ℤ) ∣ n * s ^ 2 + 1) :
    (↑(2 * m : ℕ) : ℤ) ∣ n * s ^ 2 + 1 := by
  have h2m : IsCoprime (2 : ℤ) m := by
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hm)
  push_cast
  refine h2m.mul_dvd ?_ h
  rw [← even_iff_two_dvd]
  have h' : Odd (n : ℤ) := by exact_mod_cast hn
  exact (h'.mul hs.pow).add_odd odd_one

theorem inverse_residues {m : ℕ} (hm : Odd m) (P : Pattern m) :
    (↑(2 * m : ℕ) : ℤ) ∣ ↑(P.A * P.B : ℕ) * (1 : ℤ) ^ 2 + 1 ∧
    (↑(2 * m : ℕ) : ℤ) ∣ ↑(P.C * P.D : ℕ) * ((m : ℤ) + 2) ^ 2 + 1 := by
  rcases P with ⟨Z,Y,A,B,C,D,hY,hZ,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩,a,b,c,d,p,q,r,s⟩
  have ho := Nat.odd_iff.mp hm
  constructor
  · apply odd_mod_double (n := A * B) hm (Odd.mul (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega)) odd_one
    push_cast
    exact ⟨B * (3 * k - l) + k + l, by
      linear_combination B * (a + 3 * hk - hl) + b + hk + hl⟩
  apply odd_mod_double (n := C * D) hm (Odd.mul (by rw [Nat.odd_iff]; omega)
    (by rw [Nat.odd_iff]; omega)) (by rw [Int.odd_iff]; omega)
  push_cast
  exact ⟨2 * D * (2 * k + l) - (2 * k - l) + C * D * (m + 4), by
    linear_combination 2 * D * (2 * c + 2 * hk + hl) - (2 * d + 2 * hk - hl)⟩

/-- Each admissible quadruple gives the prescribed two rational projections. -/
theorem of_pattern {m : ℕ} (hm : Odd m) (P : Pattern m) :
    Projections (2 * m) (1 / 2 - (P.Y : ℚ) / P.Z) ((P.Y : ℚ) / P.Z) := by
  have hZ : (0 : ℚ) < P.Z := by exact_mod_cast (show 0 < P.Z from
    lt_trans (mul_pos (by decide : (0 : ℤ) < 4) P.y_pos) P.cone)
  obtain ⟨h₁,h₂⟩ := splitting hm P
  obtain ⟨hu,hv⟩ := inverse_residues hm P
  refine projections_of_pair hm (z := 2 * P.Z) (w := P.Z) (by positivity) hZ.ne' ?_ ?_
    (mul_pos P.primeA.pos P.primeB.pos) (mul_pos P.primeC.pos P.primeD.pos) h₁ h₂ 1
    ((m : ℤ) + 2) hu hv
  · have ha : (P.A : ℚ) = 3 * P.Z - 2 * P.Y := by exact_mod_cast P.formA
    have hb : (P.B : ℚ) = P.Z + 2 * P.Y := by exact_mod_cast P.formB
    rw [Nat.cast_mul, ha, hb]
    field_simp
    ring
  have hc : (P.C : ℚ) = P.Z + P.Y := by exact_mod_cast P.formC
  have hd : (P.D : ℚ) = P.Z - P.Y := by exact_mod_cast P.formD
  rw [Nat.cast_mul, hc, hd]
  field_simp
  ring

/-- Positive axial components ensure five distinct vertices. -/
theorem positive_projections {m : ℕ} (hm : Odd m) (P : Pattern m) :
    ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x + y = 1 / 2 ∧ Projections (2 * m) x y := by
  have hy : (0 : ℚ) < P.Y := by exact_mod_cast P.y_pos
  have hz : 4 * (P.Y : ℚ) < P.Z := by exact_mod_cast P.cone
  have hz' : (0 : ℚ) < P.Z := by linarith
  refine ⟨_, _, ?_, div_pos hy hz', ?_, of_pattern hm P⟩
  · rw [sub_pos, div_lt_div_iff₀ hz' (by norm_num)]
    linarith
  ring

end RationalPentagons
