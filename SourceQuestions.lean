import EuclideanSpectrum
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Projection

/-!
# Four questions about the Euclidean distance graph on rational triples

The public statements use only definitions from Lean, Mathlib and its dependencies.
The proofs reuse the classification and the symmetric pentagon construction.
-/

namespace SourceQuestions

open RationalPentagons UnitDistanceSpace InducedCycles

/-- At positive distance, symmetrizing and discarding loops changes nothing. -/
theorem metric_adj {d : ℝ} (hd : 0 < d) (x y : Fin 3 → ℚ) :
    let ι (u : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (u i : ℝ))
    (SimpleGraph.fromRel (fun u v => dist (ι u) (ι v) = d)).Adj x y ↔
      dist (ι x) (ι y) = d :=
  ⟨fun h => h.2.elim id (fun e => (dist_comm _ _).trans e),
   fun e => ⟨fun h => hd.ne ((dist_self _).symm.trans (h ▸ e)), .inl e⟩⟩

/-- Rational triples cannot realize a distance with irrational square. -/
theorem no_edge_of_irrational_sq {d : ℝ} (h : Irrational (d ^ 2)) (x y : Fin 3 → ℚ) :
    let ι (u : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (u i : ℝ))
    dist (ι x) (ι y) ≠ d :=
  fun e =>
    have hn : 0 ≤ (RationalPentagons.sq (x - y) : ℝ) :=
      Rat.cast_nonneg.mpr (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
        mul_self_nonneg ((x - y) i))
    have he := (real_dist x y).symm.trans e
    h ⟨RationalPentagons.sq (x - y),
      (Real.sq_sqrt hn).symm.trans (congrArg (· ^ 2) he)⟩

-- Express a finite minimum by a witness and a lower bound for all odd cycles.
private theorem least_of_girth {V : Type} {G : SimpleGraph V} {k : ℕ}
    (h : oddGirth G = k) :
    IsLeast {n : ℕ | ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ Odd w.length ∧ w.length = n} k :=
  let ⟨v, w, hc, ho, hw⟩ := oddGirth_attained (G := G)
    (fun e => ENat.natCast_ne_top k (h.symm.trans e))
  ⟨⟨v, w, hc, ho, ENat.natCast_inj.mp (hw.symm.trans h)⟩,
   fun _ ⟨_, u, _, hu, e⟩ =>
     (ENat.natCast_le_natCast.mp (h.symm.le.trans (oddGirth_le_of_closed_walk u hu))).trans_eq e⟩

private theorem empty_of_girth {V : Type} {G : SimpleGraph V} (h : oddGirth G = ⊤) :
    {n : ℕ | ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ Odd w.length ∧ w.length = n} = ∅ ∧
    G.Colorable 2 :=
  ⟨Set.eq_empty_of_forall_notMem fun _ ⟨_, w, _, ho, _⟩ =>
    (ENat.natCast_lt_top w.length).not_ge (h.symm.le.trans (oddGirth_le_of_closed_walk w ho)),
   oddGirth_eq_top_iff.mp h⟩

open Classical in
/-- Sheng Bau, Peter Johnson and Matt Noble (2021), Question 3, p. 23.
The third alternative gives both the empty length set and bipartiteness. -/
theorem bau_johnson_noble_q3 (d : ℝ) (hd : 0 < d) :
    let ι (u : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (u i : ℝ))
    let G := SimpleGraph.fromRel (fun u v => dist (ι u) (ι v) = d)
    let L := {n : ℕ | ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ Odd w.length ∧ w.length = n}
    IsLeast L 3 ∨ IsLeast L 5 ∨ (L = ∅ ∧ G.Colorable 2) :=
  let G := SimpleGraph.fromRel (fun u v => dist (realPoint u) (realPoint v) = d)
  if hi : Irrational (d ^ 2) then
    have hg : G = ⊥ := SimpleGraph.eq_bot_iff_forall_not_adj.mpr fun x y h =>
      no_edge_of_irrational_sq hi x y ((metric_adj hd x y).mp h)
    .inr (.inr (empty_of_girth (oddGirth_eq_top_iff.mpr
      (SimpleGraph.Colorable.mono (Nat.le_succ 1) (SimpleGraph.colorable_one_iff.mpr hg)))))
  else
    let ⟨t, ht⟩ := exists_rat_of_not_irrational hi
    have hp : 0 < t := Rat.cast_pos.mp ((sq_pos_of_pos hd).trans_eq ht)
    have hs : Real.sqrt (t : ℝ) = d := (congrArg Real.sqrt ht.symm).trans (Real.sqrt_sq hd.le)
    have hg : G = distanceGraph ℚ 3 t :=
      SimpleGraph.ext (funext fun x => funext fun y => propext <|
        (metric_adj hd x y).trans (hs ▸ (real_edge_rat hp x y).symm))
    have h := (congrArg oddGirth hg).trans (rational_odd_girth hp)
    if he : Even (padicValRat 2 t) then
      .inr (.inr (empty_of_girth (h.trans (if_pos he))))
    else if ho : OddInert t then
      .inr (.inl (least_of_girth (k := 5) ((h.trans (if_neg he)).trans (if_pos ho))))
    else
      .inl (least_of_girth (k := 3) ((h.trans (if_neg he)).trans (if_neg ho)))

/-- Gaston A. Brouwer, Jonathan Joe and Matt Noble (2024), Conjecture 2, pp. 2 and 14.
Only the part s in the decomposition t = a²s has to be squarefree. -/
theorem brouwer_joe_noble_c2 (t a s : ℕ) (ht : t % 4 = 2)
    (ha : t = a ^ 2 * s) (hs : Squarefree s)
    (hf : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ s ∧ p % 3 = 2) :
    let ι (u : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (u i : ℝ))
    let G := SimpleGraph.fromRel (fun u v => dist (ι u) (ι v) = Real.sqrt t)
    IsLeast {n : ℕ | ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ Odd w.length ∧ w.length = n} 5 :=
  let ⟨p, hp, ho, hd, hr⟩ := hf
  have hT := (squarefree_part ht ha.symm hs).mpr ⟨p, hp, ho, hr, hd⟩
  have h0 : 0 < t := by omega
  have hpos : 0 < Real.sqrt t := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr h0)
  have hg : SimpleGraph.fromRel (fun u v => dist (realPoint u) (realPoint v) = Real.sqrt t)
      = graph t := SimpleGraph.ext (funext fun x => funext fun y => propext <|
    (metric_adj hpos x y).trans (real_edge h0 x y).symm)
  least_of_girth (k := 5) ((congrArg oddGirth hg).trans (brouwer_joe_noble t hT))

-- Among five cyclic indices, two indices are neighbours or have a common neighbour.
-- This includes the case of equal indices.
private theorem induced_five {α : Type} [PseudoMetricSpace α] {d : ℝ} (P : Fin 5 → α)
    (edges : ∀ i, dist (P i) (P (i + 1)) = d)
    (free : ¬ ∃ i j k, dist (P i) (P j) = d ∧ dist (P j) (P k) = d ∧ dist (P k) (P i) = d) :
    ∀ i j, dist (P i) (P j) = d ↔ i + 1 = j ∨ j + 1 = i :=
  let N (i j : Fin 5) := i + 1 = j ∨ j + 1 = i
  have forward (i j) : N i j → dist (P i) (P j) = d :=
    fun h => h.elim (fun e => e ▸ edges i) (fun e => (dist_comm _ _).trans (e ▸ edges j))
  have cover : ∀ i j, N i j ∨ ∃ k, N i k ∧ N k j := by decide
  fun i j => ⟨fun h => (cover i j).resolve_right fun ⟨k, a, b⟩ =>
    free ⟨i, k, j, forward i k a, forward k j b, (dist_comm _ _).trans h⟩, forward i j⟩

private theorem real_midpoint (x y : Fin 3 → ℚ) :
    midpoint ℝ (realPoint x) (realPoint y) = realPoint ((1 / 2 : ℚ) • (x + y)) :=
  PiLp.ext fun i => by simp [realPoint, midpoint_eq_smul_add, invOf_eq_inv, mul_add]

/-- Jonathan Joe and Matt Noble (2023), Question 3 and Step 1, p. 10.
The same five vertices satisfy both bisector tests and have no chords. -/
theorem joe_noble_q3 (t : ℕ) (he : Even t) (hs : Squarefree t)
    (hf : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ t ∧ p % 3 = 2) :
    let ι (u : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (u i : ℝ))
    ∃ P : Fin 5 → Fin 3 → ℚ, Function.Injective P ∧
      (∀ i j, dist (ι (P i)) (ι (P j)) = Real.sqrt t ↔ i + 1 = j ∨ j + 1 = i) ∧
      dist (ι (P 2)) (ι (P 0)) = dist (ι (P 2)) (ι (P 4)) ∧
      (let M := midpoint ℝ (ι (P 1)) (ι (P 3))
       dist M (ι (P 0)) = dist M (ι (P 4))) :=
  have h4 : ¬ 4 ∣ t := fun h => Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hs 2 h))
  have h2 := Nat.even_iff.mp he
  have ht : t % 4 = 2 := by omega
  let ⟨p, hp, ho, hd, hr⟩ := hf
  have ha : (1 : ℕ) ^ 2 * t = t := (congrArg (· * t) (one_pow 2)).trans (one_mul _)
  let ⟨free, P, inj, edges, h₂, hM⟩ := metric_pentagon ht ha hs ⟨p, hp, ho, hr, hd⟩
  ⟨P, inj, induced_five (fun i => realPoint (P i)) edges
    (fun ⟨i, j, k, h⟩ => free ⟨P i, P j, P k, h⟩), h₂,
    (real_midpoint (P 1) (P 3)).symm ▸ hM⟩

/-- Jonathan Joe and Matt Noble (2023), Question 2, p. 6. Only a subgraph is required. -/
theorem joe_noble_q2 (t : ℕ) (he : Even t) (hs : Squarefree t)
    (hf : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ t ∧ p % 3 = 2) :
    let ι (u : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (u i : ℝ))
    ∃ P : Fin 5 → Fin 3 → ℚ, Function.Injective P ∧
      ∀ i, dist (ι (P i)) (ι (P (i + 1))) = Real.sqrt t :=
  let ⟨P, inj, adj, _, _⟩ := joe_noble_q3 t he hs hf
  ⟨P, inj, fun i => (adj i (i + 1)).mpr (.inl rfl)⟩

section Reflection

open AffineSubspace EuclideanGeometry
open scoped InnerProductSpace

/-- The rational reflection formula agrees with Mathlib's Euclidean plane reflection. -/
theorem reflection_formula (e w : Fin 3 → ℚ) (t : ℚ) (ht : 0 < t)
    (he : ∑ i, e i * e i = t) :
    let ι (u : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (u i : ℝ))
    let H := perpBisector (ι 0) (ι e)
    letI : Nonempty H := ⟨_, midpoint_mem_perpBisector _ _⟩
    reflection H (ι w) = ι (w + ((t - 2 * ∑ i, w i * e i) / t) • e) :=
  let a := (t - 2 * RationalPentagons.dot w e) / t
  let m := w + (a / 2) • e
  let H := perpBisector (realPoint 0) (realPoint e)
  letI : Nonempty H := ⟨_, midpoint_mem_perpBisector _ _⟩
  have ha : a * t = t - 2 * RationalPentagons.dot w e := div_mul_cancel₀ _ ht.ne'
  have hm : RationalPentagons.dot e m = RationalPentagons.sq e / 2 := by
    rw [dot_add, dot_scale, dot_flip e w,
      show RationalPentagons.dot e e = t from he, show RationalPentagons.sq e = t from he]
    linear_combination ha / 2
  have hp : realPoint m ∈ H := mem_perpBisector_iff_dist_eq.mpr
    ((real_dist m 0).trans ((congrArg (fun z : ℚ => Real.sqrt (z : ℝ)) (bisects hm)).trans
      (real_dist m e).symm))
  let v := (-(a : ℝ) / 2) • (realPoint e -ᵥ realPoint 0)
  have hv : v ∈ H.directionᗮ :=
    (direction_perpBisector (realPoint 0) (realPoint e)).symm ▸
      Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton.mpr
        ⟨-(a : ℝ) / 2, rfl⟩)
  have hr := reflection_orthogonal_vadd hp hv
  have hl : v +ᵥ realPoint m = realPoint w := PiLp.ext fun i => by
    simp [v, m, realPoint, vsub_eq_sub, vadd_eq_add]
    ring
  have hu : -v +ᵥ realPoint m = realPoint (w + a • e) := PiLp.ext fun i => by
    simp [v, m, realPoint, vsub_eq_sub, vadd_eq_add]
    ring
  (congrArg (reflection H) hl.symm).trans (hr.trans hu)

/-- Every twice-odd squared length admits a pentagon with an actual plane reflection.
It exchanges 0 with 4 and 1 with 3, and fixes 2. -/
theorem reflection_twice_odd (m : ℕ) (hm : Odd m) :
    let ι (u : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (u i : ℝ))
    ∃ P : Fin 5 → Fin 3 → ℚ, P 0 = 0 ∧ Function.Injective P ∧
      (∀ i, dist (ι (P i)) (ι (P (i + 1))) = Real.sqrt (2 * m : ℕ)) ∧
      (let H := perpBisector (ι (P 0)) (ι (P 4))
       letI : Nonempty H := ⟨_, midpoint_mem_perpBisector _ _⟩
       ∀ i, reflection H (ι (P i)) = ι (P (4 - i))) :=
  let ⟨x, y, hle, hxy, e, u, v, he, hu, hv, h₁, h₂⟩ := ordered_projections hm
  have ht : 0 < 2 * m := Nat.mul_pos (Nat.zero_lt_succ 1) hm.pos
  have edges := corner_edges ht he hu hv h₁ h₂ hxy
  let P := corners e u v x y
  let t : ℚ := ↑(2 * m : ℕ)
  have hpos : 0 < t := Nat.cast_pos.mpr ht
  have hd (i : Fin 5) : RationalPentagons.dot (P i) e =
      ![0, x * t, (x + y) * t, (x + 2 * y) * t, t] i :=
    (dot_flip _ _).trans (congrFun (corner_heights he hu hv x y) i)
  have hr (i : Fin 5) : P i + ((t - 2 * RationalPentagons.dot (P i) e) / t) • e = P (4 - i) :=
    funext fun j => by
      rw [hd]
      fin_cases i
      all_goals norm_num [P, corners, eq_sub_of_add_eq' hxy, hpos.ne', Fin.sub_def, Fin.ofNat]
      all_goals first | rfl | left | skip
      all_goals field_simp
      all_goals ring
  ⟨P, rfl, distinct_ordered ht he hu hv hxy hle edges,
   fun i => (real_edge ht _ _).mp (edges i),
   fun i => (reflection_formula e (P i) t hpos he).trans (congrArg realPoint (hr i))⟩

end Reflection

/-! ## A check at t = 22

Brouwer, Joe and Noble (2024), Theorem 4, pp. 8–9, prove C₃(22) = 9 using the
coordinate values ±2 and ±3. On p. 14 they report C₃(9t) = 5 for t in T₁,
including 22. Here we verify a specific mirror placement and the least common
denominator for five steps. We do not need the full value of C₃(22).
-/

open AffineSubspace EuclideanGeometry

/-- A reflected induced pentagon at distance √22. The integer checks give the
squared sides, squared diagonals and dot products before division by three. -/
theorem example_22 :
    let N : Fin 5 → Fin 3 → ℤ :=
      ![![0, 0, 0], ![-14, 1, 1], ![-9, 3, 14], ![-4, 16, 16], ![6, 9, 9]]
    let P (i : Fin 5) (j : Fin 3) : ℚ := N i j / 3
    let ι (u : Fin 3 → ℚ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => (u i : ℝ))
    (∀ i, ∑ j, (N (i + 1) j - N i j) ^ 2 = 198) ∧
    (∀ i, ∑ j, (N (i + 2) j - N i j) ^ 2 = ![286, 550, 286, 528, 528] i) ∧
    (∀ i, ∑ j, N i j * N 4 j = ![0, -66, 99, 264, 198] i) ∧
    P 0 = 0 ∧ Function.Injective P ∧
    (∀ i j, dist (ι (P i)) (ι (P j)) = Real.sqrt (22 : ℕ) ↔ i + 1 = j ∨ j + 1 = i) ∧
    (let H := perpBisector (ι 0) (ι (P 4))
     letI : Nonempty H := ⟨_, midpoint_mem_perpBisector _ _⟩
     ∀ i, reflection H (ι (P i)) = ι (P (4 - i))) := by
  intro N P ι
  have checks :
      (∀ i, ∑ j, (N (i + 1) j - N i j) ^ 2 = 198) ∧
      (∀ i, ∑ j, (N (i + 2) j - N i j) ^ 2 = ![286, 550, 286, 528, 528] i) ∧
      (∀ i, ∑ j, N i j * N 4 j = ![0, -66, 99, 264, 198] i) ∧
      (∀ j, P 0 j = 0) ∧ (∀ i j, P i 0 = P j 0 → i = j) ∧
      (∀ i j, RationalPentagons.sq (P i - P j) = (↑(22 : ℕ) : ℚ) ↔ i + 1 = j ∨ j + 1 = i) ∧
      (∑ j, P 4 j * P 4 j = 22) ∧
      (∀ i j, (P i + ((22 - 2 * ∑ k, P i k * P 4 k) / 22) • P 4) j = P (4 - i) j) := by
    decide +kernel
  have h22 : 0 < (22 : ℕ) := Nat.succ_pos 21
  exact
    let ⟨sides, diagonals, heights, zero, inj, adj, norm, mirror⟩ := checks
    ⟨sides, diagonals, heights, funext zero, fun i j h => inj i j (congrFun h 0),
     fun i j => (real_edge h22 (P i) (P j)).symm.trans
       ((and_iff_right h22).trans (adj i j)),
     fun i => (reflection_formula (P 4) (P i) 22 (Nat.cast_pos.mpr h22) norm).trans
       (congrArg ι (funext (mirror i)))⟩

-- Check the absolute values in a bounded box, then the five signed entries on one axis.
private theorem box :
    ∀ x y z : Fin 10,
      let r := (x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2 + (z.val : ℤ) ^ 2
      (r = 22 → x.val = 2 ∨ x.val = 3) ∧ (r = 88 → x.val = 4 ∨ x.val = 6) := by
  decide +kernel

private def steps : Fin 4 → ℤ := ![2, -2, 3, -3]

private theorem row :
    ∀ a b c d e, steps a + steps b + steps c + steps d + steps e = 0 →
      steps a ^ 2 + steps b ^ 2 + steps c ^ 2 + steps d ^ 2 + steps e ^ 2 = 30 := by
  decide +kernel

private theorem component {D x y z : ℤ} (hD : D = 1 ∨ D = 2)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 22 * D ^ 2) :
    ∃ k, x = steps k * D :=
  have hsq : (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 + (z.natAbs : ℤ) ^ 2 = 22 * D ^ 2 := by
    simpa only [pow_two, Int.natAbs_mul_self'] using h
  have hm : (D = 1 ∧ D ^ 2 = 1) ∨ (D = 2 ∧ D ^ 2 = 4) :=
    hD.imp (fun e => ⟨e, congrArg (· ^ 2) e⟩) (fun e => ⟨e, congrArg (· ^ 2) e⟩)
  have small (a : ℤ) (h : a ^ 2 ≤ 88) : a.natAbs < 10 :=
    (Int.natAbs_lt_iff_mul_self_lt (b := 10)).mpr (lt_of_le_of_lt
      ((pow_two a).symm.le.trans h) (show (88 : ℤ) < 10 * 10 from by decide))
  have hnn := And.intro (sq_nonneg x) (And.intro (sq_nonneg y) (sq_nonneg z))
  have hb : x ^ 2 ≤ 88 ∧ y ^ 2 ≤ 88 ∧ z ^ 2 ≤ 88 := by omega
  have test := box ⟨_, small x hb.1⟩ ⟨_, small y hb.2.1⟩ ⟨_, small z hb.2.2⟩
  have h₁ : D ^ 2 = 1 → x.natAbs = 2 ∨ x.natAbs = 3 :=
    fun u => test.1 (hsq.trans (congrArg (22 * ·) u))
  have h₂ : D ^ 2 = 4 → x.natAbs = 4 ∨ x.natAbs = 6 :=
    fun u => test.2 (hsq.trans (congrArg (22 * ·) u))
  have hx : x = 2 * D ∨ x = -2 * D ∨ x = 3 * D ∨ x = -3 * D := by omega
  hx.elim (fun h => ⟨0, h⟩) fun h => h.elim (fun h => ⟨1, h⟩) fun h =>
    h.elim (fun h => ⟨2, h⟩) (fun h => ⟨3, h⟩)

private theorem row_sum (q : Fin 5 → ℤ) {D : ℤ} (hne : D ≠ 0)
    (hc : ∑ i, q i = 0) (hq : ∀ i, ∃ k, q i = steps k * D) :
    ∑ i, q i ^ 2 = 30 * D ^ 2 :=
  let k i := Classical.choose (hq i)
  have he (i) : q i = steps (k i) * D := Classical.choose_spec (hq i)
  have hz : ∑ i, steps (k i) = 0 := mul_right_cancel₀ hne <| calc
    _ = ∑ i, steps (k i) * D := Finset.sum_mul _ _ _
    _ = ∑ i, q i := Finset.sum_congr rfl fun i _ => (he i).symm
    _ = 0 * D := hc.trans (zero_mul _).symm
  have hr := row (k 0) (k 1) (k 2) (k 3) (k 4)
    ((Fin.sum_univ_five (fun i => steps (k i))).symm.trans hz)
  calc
    _ = ∑ i, steps (k i) ^ 2 * D ^ 2 := Finset.sum_congr rfl fun i _ =>
      (congrArg (· ^ 2) (he i)).trans (mul_pow _ _ _)
    _ = (∑ i, steps (k i) ^ 2) * D ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = _ := congrArg (· * D ^ 2) ((Fin.sum_univ_five _).trans hr)

-- Summing by side gives 110D². Summing by coordinate gives 90D².
private theorem no_small_walk (D : ℤ) (hD : D = 1 ∨ D = 2)
    (P : Fin 5 → Fin 3 → ℤ)
    (h : ∀ i, ∑ j, (P (i + 1) j - P i j) ^ 2 = 22 * D ^ 2) : False :=
  let A (i : Fin 5) (j : Fin 3) := P (i + 1) j - P i j
  have hc (j) : ∑ i, A i j = 0 := (Finset.sum_sub_distrib _ _).trans
    (sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun i => P i j)))
  have hq (j : Fin 3) (i : Fin 5) : ∃ k, A i j = steps k * D :=
    have hs := (Fin.sum_univ_three (fun l => A i (j + l) ^ 2)).symm.trans
      ((Equiv.sum_comp (Equiv.addLeft j) (fun l => A i l ^ 2)).trans (h i))
    add_zero j ▸ component hD hs
  have hne : D ≠ 0 := by omega
  have axis j := row_sum (fun i => A i j) hne (hc j) (hq j)
  have total : (∑ i, ∑ j, A i j ^ 2) = ∑ j, ∑ i, A i j ^ 2 := Finset.sum_comm
  have side (i) : ∑ j, A i j ^ 2 = 22 * D ^ 2 := h i
  have hp := sq_pos_of_ne_zero hne
  by
    simp [side, axis] at total
    omega

/-- The least positive common denominator, even allowing repeated vertices.
The integer numerator differences have squared length 22D². -/
theorem least_denominator_22 :
    IsLeast {D : ℕ | 0 < D ∧ ∃ P : Fin 5 → Fin 3 → ℤ,
      ∀ i, ∑ j, (P (i + 1) j - P i j) ^ 2 = 22 * (D : ℤ) ^ 2} 3 :=
  ⟨⟨Nat.succ_pos 2, _, example_22.1⟩,
   fun D ⟨hd, P, h⟩ => le_of_not_gt fun hlt => no_small_walk D (by omega) P h⟩

end SourceQuestions
