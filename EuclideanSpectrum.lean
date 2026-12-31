import RationalPentagonTheorem

/-!
# The statements with the real Euclidean metric

We compare the actual Euclidean distances of rational points in ℝ³
and the ordinary squarefree part of the integral squared length.
-/

open UnitDistanceSpace InducedCycles SimpleGraph

namespace RationalPentagons

noncomputable def realPoint (P : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (P i : ℝ))

theorem real_dist (P Q : Fin 3 → ℚ) :
    dist (realPoint P) (realPoint Q) = Real.sqrt (sq (P-Q) : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [realPoint, WithLp.ofLp_toLp,Real.dist_eq, sq_abs,sq,dot,Pi.sub_apply]
  push_cast
  simp only [pow_two]

theorem real_edge {t : ℕ} (ht : 0 < t) (P Q : Fin 3 → ℚ) :
    (graph t).Adj P Q ↔ dist (realPoint P) (realPoint Q) = Real.sqrt t := by
  rw [real_dist]
  have h0 : 0 ≤ (sq (P-Q) : ℝ) := by
    simp only [sq,dot, ← pow_two]
    positivity
  rw [Real.sqrt_inj h0 (by positivity)]
  change (0 < t ∧ sq (P-Q) = (t : ℚ)) ↔ _
  rw [and_iff_right ht]
  norm_cast

/-- The arithmetic predicate agrees with the squarefree-part definition
even when t itself is not squarefree. -/
theorem squarefree_part {t a s : ℕ} (ht : t % 4 = 2) (ha : a^2*s = t) (hs : Squarefree s) :
    InT t ↔ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p % 3 = 2 ∧ p ∣ s := by
  have ha0 : (a : ℚ) ≠ 0 := by
    have H : a ≠ 0 := by rintro rfl; norm_num at ha; omega
    exact_mod_cast H
  have hcast : (t : ℚ) = (a : ℚ)^2*s := by exact_mod_cast ha.symm
  have key (p : ℕ) (hp : p.Prime) : Odd (padicValNat p t) ↔ p ∣ s := by
    have H := odd_val_iff hp ha0 hs.ne_zero hcast
    rw [padicValRat.of_nat, Int.odd_coe_nat] at H
    rw [H,← Nat.factorization_def _ hp,hp.dvd_iff_one_le_factorization hs.ne_zero,Nat.odd_iff]
    have hl := (Nat.squarefree_iff_factorization_le_one hs.ne_zero).mp hs p
    omega
  rw [InT, and_iff_right ht]
  exact ⟨fun ⟨p,hp,ho,hr,hv⟩ => ⟨p,hp,ho,hr,(key p hp).mp hv⟩,
    fun ⟨p,hp,ho,hr,hv⟩ => ⟨p,hp,ho,hr,(key p hp).mpr hv⟩⟩

/-- Metric restatement, explicitly in real Euclidean distance. The squarefree
part may be supplied by any factorization t = a²s. The pair of equalities
expresses the symmetry in Question 3. -/
theorem metric_pentagon {t a s : ℕ} (ht : t % 4 = 2)
    (ha : a^2*s = t) (hs : Squarefree s)
    (hf : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p % 3 = 2 ∧ p ∣ s) :
    (¬ ∃ A B C : Fin 3 → ℚ,
        dist (realPoint A) (realPoint B) = Real.sqrt t ∧
        dist (realPoint B) (realPoint C) = Real.sqrt t ∧
        dist (realPoint C) (realPoint A) = Real.sqrt t) ∧
    ∃ P : Fin 5 → Fin 3 → ℚ, Function.Injective P ∧
      (∀ i, dist (realPoint (P i)) (realPoint (P (i+1))) = Real.sqrt t) ∧
      dist (realPoint (P 2)) (realPoint (P 0)) = dist (realPoint (P 2)) (realPoint (P 4)) ∧
      (let M := (1/2 : ℚ) • (P 1 + P 3)
       dist (realPoint M) (realPoint (P 0)) = dist (realPoint M) (realPoint (P 4))) := by
  have h := (squarefree_part ht ha hs).mpr hf
  have h0 : 0 < t := by omega
  obtain ⟨P,hi,he,h₂,hM⟩ := symmetric_inT h
  refine ⟨?_,P,hi,fun i => (real_edge h0 _ _).mp (he i),?_,?_⟩
  · simpa only [← real_edge h0] using triangle_free h
  · rw [real_dist, real_dist, h₂]
  dsimp only; rw [real_dist,real_dist,hM]

theorem real_edge_rat {t : ℚ} (ht : 0 < t) (P Q : Fin 3 → ℚ) :
    (distanceGraph ℚ 3 t).Adj P Q ↔
      dist (realPoint P) (realPoint Q) = Real.sqrt (t : ℝ) := by
  rw [real_dist]
  have h0 : 0 ≤ (sq (P-Q) : ℝ) := by
    simp only [sq,dot, ← pow_two]
    positivity
  rw [Real.sqrt_inj h0 (by positivity)]
  have e : ∑ i, (P i - Q i)^2 = sq (P-Q) := by
    simp only [sq, dot, Pi.sub_apply,pow_two]
  change (P ≠ Q ∧ ∑ i, (P i-Q i)^2 = t) ↔ _
  rw [e]
  norm_cast
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp [sq,dot] at h
  exact ht.ne h

open Classical in
/-- The left side uses only the ordinary Euclidean metric, with indices
read cyclically. The right side uses the arithmetic of the squared length. -/
theorem metric_spectrum {t : ℚ} (ht : 0 < t) (n : ℕ) :
    (3 ≤ n ∧ ∃ P : Fin n → Fin 3 → ℚ, Function.Injective P ∧ ∀ i j : Fin n,
      dist (realPoint (P i)) (realPoint (P j)) = Real.sqrt (t : ℝ) ↔
        (i.val+1) % n = j.val ∨ (j.val+1) % n = i.val) ↔
      if SevenClass t then False
      else if Even (padicValRat 2 t) then 4 ≤ n ∧ Even n
      else if OddInert t then 4 ≤ n else 3 ≤ n := by
  simp only [← real_edge_rat ht]
  exact rational_induced_lengths ht n

end RationalPentagons
