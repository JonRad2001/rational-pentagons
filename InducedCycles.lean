/-
Induced cycles in distance graphs over ordered fields, in particular over the rationals.
Initiated by Jonathan Radeck. The extension by a translated arc follows a proof idea supplied in
the project. Generalisation, formal proof and Lean text: Claude Opus 5.6.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/
import SymmetricPentagons
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic

/-!
# Induced cycles in rational distance graphs

`distanceGraph K d t` joins two different points of `K ^ d` when their squared distance is `t`.
Here `K` is any ordered field, for instance `ℚ`. The value `t` is an arbitrary element of `K`.

* `extend_by_two`: for `d ≥ 2` an induced cycle of length `n ≥ 4` gives one of length `n + 2`.
* `all_of_same_parity`: hence all larger lengths of the same parity occur.
* `even_cycles`: every realized distance has induced cycles of all even lengths from four on.
* `boxProd_isIndContained`: finite induced subgraphs are closed under Cartesian products.
* `cubes`: every realized distance has induced cubes of every dimension.
* `cycle_lengths`: for `d ≥ 3` and a realized distance the lengths of induced cycles are the even
  numbers from four on and the odd numbers from the odd girth on.
* `all_of_symmetric`, `symmetric_lengths`, `lengths_of_oddGirth_five`: the pentagon files.

The proof. Let `A` and `B` be two finite induced subgraphs. We choose a linear isometry `r` and map
`(a, b)` to `a + r b`. If `d` and `d'` are nonzero differences in `A` and `B`, then
`|d + r d'|² = c` has to be avoided for `c = 0` and `c = t`. For the reflection `r` along `v` this is
a quadratic equation in `v` which does not hold identically. Over an infinite field finitely many
such equations leave a common `v` free. For `B` an edge this is a translation by a vector of squared
length `t`. The prism over an `n`-cycle contains an induced cycle of length `n + 2`.

No theorem is assumed. No claim about priority is made.
-/

open SimpleGraph

namespace InducedCycles

/-! ## Induced cycles and prisms -/

section Graph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

/-- `G` contains an induced cycle of length `n`: an injective enumeration `P 0, ..., P (n-1)`
whose adjacent pairs are exactly the pairs of cyclic neighbours. -/
def HasInducedCycle (G : SimpleGraph V) (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ P : Fin n → V, Function.Injective P ∧
    ∀ i j : Fin n, G.Adj (P i) (P j) ↔ (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

theorem next_iff (i j : Fin n) :
    (i.val + 1) % n = j.val ↔ i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0) := by
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have e : i.val + 1 = n := by omega
    rw [e, Nat.mod_self]; omega

theorem sub_val_eq_one (hn : 3 ≤ n) (i j : Fin n) :
    (i - j).val = 1 ↔ (j.val + 1) % n = i.val := by
  have hi := i.isLt
  have hj := j.isLt
  rw [next_iff, Fin.sub_def]
  change (n - j.val + i.val) % n = 1 ↔ _
  rcases Nat.lt_or_ge (n - j.val + i.val) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

/-- The definition agrees with an induced copy of Mathlib's cycle graph. -/
theorem hasInducedCycle_iff : HasInducedCycle G n ↔ 3 ≤ n ∧ cycleGraph n ⊴ G := by
  refine and_congr_right fun hn => ⟨?_, ?_⟩
  · rintro ⟨P, hP, h⟩
    refine ⟨⟨⟨P, hP⟩, fun {i j} => ?_⟩⟩
    rw [cycleGraph_adj', sub_val_eq_one hn, sub_val_eq_one hn]
    exact (h i j).trans or_comm
  · rintro ⟨f⟩
    refine ⟨f, f.injective, fun i j => ?_⟩
    rw [f.map_adj_iff, cycleGraph_adj', sub_val_eq_one hn, sub_val_eq_one hn, or_comm]

theorem HasInducedCycle.mono (h : HasInducedCycle G n) (f : G ⊴ H) : HasInducedCycle H n := by
  rw [hasInducedCycle_iff] at h ⊢
  exact ⟨h.1, h.2.trans f⟩

/-- Three vertices of a cycle and a shifted copy of the complementary arc. -/
theorem HasInducedCycle.prism (hn : 4 ≤ n) (h : HasInducedCycle G n) :
    HasInducedCycle (G □ (⊤ : SimpleGraph Bool)) (n + 2) := by
  obtain ⟨-, P, hP, h⟩ := h
  let k (i : Fin (n + 2)) : Fin n :=
    if h₂ : i.val ≤ 2 then ⟨i.val, by omega⟩
    else if h₃ : i.val ≤ n then ⟨i.val - 1, by omega⟩ else ⟨0, by omega⟩
  have hk (i : Fin (n + 2)) : (k i).val =
      if i.val ≤ 2 then i.val else if i.val ≤ n then i.val - 1 else 0 := by
    dsimp only [k]; split_ifs <;> rfl
  refine ⟨by omega, fun i => (P (k i), decide (2 < i.val)), ?_, ?_⟩
  · intro i j e
    rw [Prod.mk.injEq, hP.eq_iff, Fin.ext_iff, hk, hk, decide_eq_decide] at e
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    obtain ⟨e₁, e₂⟩ := e
    split_ifs at e₁ <;> omega
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [boxProd_adj, h, hP.eq_iff, next_iff, next_iff, next_iff, next_iff, Fin.ext_iff,
      hk, hk, top_adj, decide_eq_decide, Ne, decide_eq_decide]
    split_ifs <;> (try simp only [false_or, and_true]) <;> omega

/-- The product of two edges is a square. -/
theorem square : HasInducedCycle ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)) 4 := by
  refine ⟨by norm_num, ![(false, false), (true, false), (true, true), (false, true)], ?_, ?_⟩
  · decide
  · simp only [boxProd_adj, top_adj]
    decide

end Graph

/-! ## Avoiding finitely many quadratic conditions -/

section Avoid
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Functions whose restriction to every line is a polynomial. -/
def PolyLine (q : V → K) : Prop :=
  ∀ v u : V, ∃ p : Polynomial K, ∀ s : K, q (v + s • u) = p.eval s

theorem PolyLine.const (c : K) : PolyLine fun _ : V => c :=
  fun _ _ => ⟨.C c, by simp⟩

theorem PolyLine.linear (l : V →ₗ[K] K) : PolyLine l :=
  fun v u => ⟨.C (l v) + .X * .C (l u), fun s => by simp; ring⟩

theorem PolyLine.add {p q : V → K} (hp : PolyLine p) (hq : PolyLine q) :
    PolyLine fun v => p v + q v := fun v u => by
  obtain ⟨a, ha⟩ := hp v u
  obtain ⟨b, hb⟩ := hq v u
  exact ⟨a + b, by simp [ha, hb]⟩

theorem PolyLine.mul {p q : V → K} (hp : PolyLine p) (hq : PolyLine q) :
    PolyLine fun v => p v * q v := fun v u => by
  obtain ⟨a, ha⟩ := hp v u
  obtain ⟨b, hb⟩ := hq v u
  exact ⟨a * b, by simp [ha, hb]⟩

theorem PolyLine.form (B : LinearMap.BilinForm K V) : PolyLine fun v => B v v :=
  fun v u => ⟨.C (B v v) + .X * .C (B v u + B u v) + .X ^ 2 * .C (B u u), fun s => by
    simp; ring⟩

theorem PolyLine.prod {ι : Type*} (s : Finset ι) {q : ι → V → K} (h : ∀ i, PolyLine (q i)) :
    PolyLine fun v => ∏ i ∈ s, q i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyLine.const 1
  | insert a s ha ih => simpa [Finset.prod_insert ha] using (h a).mul ih

/-- Over an infinite field two such functions which do not vanish identically have a common
point outside their zero sets. -/
theorem PolyLine.common [Infinite K] {p q : V → K} (hp : PolyLine p) (hq : PolyLine q)
    (h₁ : ∃ v, p v ≠ 0) (h₂ : ∃ v, q v ≠ 0) : ∃ v, p v * q v ≠ 0 := by
  obtain ⟨v, hv⟩ := h₁
  obtain ⟨u, hu⟩ := h₂
  obtain ⟨a, ha⟩ := hp v (u - v)
  obtain ⟨b, hb⟩ := hq v (u - v)
  by_contra! hcon
  have h0 : a * b = 0 := Polynomial.funext fun s => by
    rw [Polynomial.eval_mul, ← ha, ← hb, hcon, Polynomial.eval_zero]
  rcases mul_eq_zero.mp h0 with h | h
  · apply hv
    have := ha 0
    rwa [zero_smul, add_zero, h, Polynomial.eval_zero] at this
  · apply hu
    have := hb 1
    rwa [one_smul, add_sub_cancel, h, Polynomial.eval_zero] at this

/-- Finitely many proper zero sets do not cover the space. -/
theorem exists_generic [Infinite K] {ι : Type*} [Finite ι] {q : ι → V → K}
    (hq : ∀ i, PolyLine (q i)) (h : ∀ i, ∃ v, q i v ≠ 0) : ∃ v, ∀ i, q i v ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ v, ∏ i ∈ s, q i v ≠ 0 by
    obtain ⟨v, hv⟩ := H Finset.univ
    exact ⟨v, fun i => Finset.prod_ne_zero_iff.mp hv i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨v, hv⟩ := (hq a).common (PolyLine.prod s hq) (h a) ih
    exact ⟨v, by rwa [Finset.prod_insert ha]⟩

end Avoid

section Form
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- A symmetric form without isotropic vectors in dimension at least two. -/
structure Euclidean (B : LinearMap.BilinForm K V) : Prop where
  two : (2 : K) ≠ 0
  symm : ∀ x y, B x y = B y x
  aniso : ∀ x, B x x = 0 → x = 0
  perp : ∀ a, ∃ v, v ≠ 0 ∧ B a v = 0

/-- The reflection along `v`. -/
def mirror (B : LinearMap.BilinForm K V) (v : V) : V →ₗ[K] V :=
  LinearMap.id - (B v).smulRight ((2 / B v v) • v)

theorem mirror_apply (v x : V) : mirror B v x = x - (2 * B v x / B v v) • v := by
  simp [mirror, smul_smul]
  ring_nf

theorem mirror_form (h : Euclidean B) {v : V} (hv : v ≠ 0) (x y : V) :
    B (mirror B v x) (mirror B v y) = B x y := by
  have h0 : B v v ≠ 0 := fun e => hv (h.aniso v e)
  simp only [mirror_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, h.symm x v]
  field_simp
  ring

theorem form_add (h : Euclidean B) (x y : V) :
    B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
  simp only [map_add, LinearMap.add_apply, h.symm y x]; ring

/-- The equation `|d + mirror v d'|² = c`, cleared of denominators. -/
def defect (B : LinearMap.BilinForm K V) (d d' : V) (c : K) (v : V) : K :=
  (B d d + 2 * B d d' + B d' d' - c) * B v v + (-4) * (B d v * B d' v)

theorem defect_polyLine (d d' : V) (c : K) : PolyLine (defect B d d' c) :=
  ((PolyLine.const _).mul (.form B)).add
    ((PolyLine.const _).mul ((PolyLine.linear (B d)).mul (.linear (B d'))))

theorem defect_iff (h : Euclidean B) {v : V} (hv : v ≠ 0) (d d' : V) (c : K) :
    defect B d d' c v = 0 ↔ B (d + mirror B v d') (d + mirror B v d') = c := by
  have h0 : B v v ≠ 0 := fun e => hv (h.aniso v e)
  have key : defect B d d' c v =
      (B (d + mirror B v d') (d + mirror B v d') - c) * B v v := by
    rw [form_add h, mirror_form h hv, mirror_apply, map_sub, map_smul, smul_eq_mul,
      h.symm v d', defect]
    field_simp
    ring
  rw [key, mul_eq_zero, or_iff_left h0, sub_eq_zero]

theorem two_functionals (h : Euclidean B) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ v, B a v * B b v ≠ 0 := by
  have ha' : B a a ≠ 0 := fun e => ha (h.aniso a e)
  have hb' : B b b ≠ 0 := fun e => hb (h.aniso b e)
  by_cases hab : B a b = 0
  · refine ⟨a + b, ?_⟩
    rw [map_add, map_add, h.symm b a, hab, add_zero, zero_add]
    exact mul_ne_zero ha' hb'
  · exact ⟨a, mul_ne_zero ha' (by rwa [h.symm b a])⟩

theorem four_ne (h : Euclidean B) : (-4 : K) ≠ 0 := by
  have : (-4 : K) = -(2 * 2) := by norm_num
  rw [this]
  exact neg_ne_zero.mpr (mul_ne_zero h.two h.two)

theorem defect_proper (h : Euclidean B) {d d' : V} (hd : d ≠ 0) (hd' : d' ≠ 0) (c : K) :
    ∃ v, defect B d d' c v ≠ 0 := by
  by_cases hk : B d d + 2 * B d d' + B d' d' - c = 0
  · obtain ⟨v, hv⟩ := two_functionals h hd hd'
    refine ⟨v, ?_⟩
    rw [defect, hk, zero_mul, zero_add]
    exact mul_ne_zero (four_ne h) hv
  · obtain ⟨v, hv, h0⟩ := h.perp d
    refine ⟨v, ?_⟩
    rw [defect, h0, zero_mul, mul_zero, add_zero]
    exact mul_ne_zero hk fun e => hv (h.aniso v e)

end Form

/-! ## Cartesian products of induced subgraphs -/

section Product
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- Points at value `t` of the form are joined. -/
def formGraph (B : LinearMap.BilinForm K V) (t : K) : SimpleGraph V where
  Adj x y := x ≠ y ∧ B (x - y) (x - y) = t
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rw [← h.2, ← neg_sub x y, map_neg, map_neg, LinearMap.neg_apply, neg_neg]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Some linear isometry moves the vectors `d'` into general position with respect to the
vectors `d`: no sum has a value in the prescribed finite list. -/
theorem exists_generic_isometry [Infinite K] (h : Euclidean B) {ι κ : Type*} [Finite ι] [Finite κ]
    (d d' : ι → V) (c : κ → K) : ∃ r : V →ₗ[K] V, (∀ x y, B (r x) (r y) = B x y) ∧
      ∀ i, d i ≠ 0 → d' i ≠ 0 → ∀ j, B (d i + r (d' i)) (d i + r (d' i)) ≠ c j := by
  classical
  obtain ⟨v₀, hv₀, -⟩ := h.perp 0
  let q (x : Option (ι × κ)) : V → K := x.elim (fun v => B v v) fun x =>
    if d x.1 ≠ 0 ∧ d' x.1 ≠ 0 then defect B (d x.1) (d' x.1) (c x.2) else fun _ => 1
  obtain ⟨v, hv⟩ := exists_generic (q := q) (by
      rintro (_ | x)
      · exact .form B
      · simp only [q, Option.elim]
        split_ifs
        exacts [defect_polyLine _ _ _, .const _])
    (by
      rintro (_ | x)
      · exact ⟨v₀, fun e => hv₀ (h.aniso _ e)⟩
      · simp only [q, Option.elim]
        split_ifs with hx
        exacts [defect_proper h hx.1 hx.2 _, ⟨0, one_ne_zero⟩])
  have hv' : v ≠ 0 := fun e => hv none (by simp [q, e])
  refine ⟨mirror B v, mirror_form h hv', fun i hi hi' j e => ?_⟩
  apply hv (some (i, j))
  simp only [q, Option.elim]
  rw [if_pos ⟨hi, hi'⟩, defect_iff h hv', e]

/-- Finite induced subgraphs are closed under Cartesian products. -/
theorem boxProd_embeds [Infinite K] (h : Euclidean B) {t : K} {X Y : Type*} [Finite X] [Finite Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (hG : G ⊴ formGraph B t) (hH : H ⊴ formGraph B t) :
    G □ H ⊴ formGraph B t := by
  obtain ⟨f⟩ := hG
  obtain ⟨g⟩ := hH
  obtain ⟨r, hr, hd⟩ := exists_generic_isometry h
    (fun i : (X × X) × (Y × Y) => f i.1.1 - f i.1.2) (fun i => g i.2.1 - g i.2.2) ![0, t]
  have hr0 {x : V} (hx : r x = 0) : x = 0 := h.aniso x (by rw [← hr, hx, map_zero])
  have hs (a a' : X) (b b' : Y) :
      f a + r (g b) - (f a' + r (g b')) = (f a - f a') + r (g b - g b') := by
    rw [map_sub]; abel
  have key (a a' : X) (b b' : Y) (ha : a ≠ a') (hb : b ≠ b') (j : Fin 2) :=
    hd ((a, a'), (b, b')) (sub_ne_zero.mpr (f.injective.ne ha))
      (sub_ne_zero.mpr (g.injective.ne hb)) j
  dsimp only at key
  refine ⟨⟨⟨fun x => f x.1 + r (g x.2), ?_⟩, ?_⟩⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ e
    have e' := sub_eq_zero.mpr e
    simp only at e'
    rw [hs] at e'
    by_cases ha : a = a'
    · subst ha
      rw [sub_self, zero_add] at e'
      rw [g.injective (sub_eq_zero.mp (hr0 e'))]
    by_cases hb : b = b'
    · subst hb
      rw [sub_self, map_zero, add_zero] at e'
      rw [f.injective (sub_eq_zero.mp e')]
    exact absurd (by rw [e', map_zero]; rfl) (key a a' b b' ha hb 0)
  · rintro ⟨a, b⟩ ⟨a', b'⟩
    change (f a + r (g b) ≠ f a' + r (g b') ∧ B (f a + r (g b) - (f a' + r (g b')))
      (f a + r (g b) - (f a' + r (g b'))) = t) ↔ _
    rw [boxProd_adj, ← sub_ne_zero, hs]
    by_cases ha : a = a'
    · subst ha
      rw [← g.map_adj_iff]
      simp only [sub_self, zero_add, hr, SimpleGraph.irrefl, false_and, false_or, and_true]
      change _ ↔ _ ≠ _ ∧ _
      rw [← sub_ne_zero (a := g b)]
      exact and_congr_left' ⟨fun h e => h (by rw [e, map_zero]), fun h e => h (hr0 e)⟩
    by_cases hb : b = b'
    · subst hb
      rw [← f.map_adj_iff]
      simp only [sub_self, map_zero, add_zero, SimpleGraph.irrefl, false_and, or_false, and_true]
      change _ ↔ _ ≠ _ ∧ _
      rw [← sub_ne_zero (a := f a)]
    · simp only [ha, hb, and_false, or_false, iff_false, not_and]
      exact fun _ => key a a' b b' ha hb 1

/-- One realized distance gives an induced edge. -/
theorem edge_embeds {W : Type*} {G : SimpleGraph W} {x y : W} (h : G.Adj x y) :
    (⊤ : SimpleGraph Bool) ⊴ G := by
  refine ⟨⟨⟨fun b => cond b x y, ?_⟩, ?_⟩⟩
  · rintro (_ | _) (_ | _) e <;> simp_all [h.ne, h.ne']
  · rintro (_ | _) (_ | _)
    · exact iff_of_false G.irrefl (by simp)
    · exact iff_of_true h.symm (by simp)
    · exact iff_of_true h (by simp)
    · exact iff_of_false G.irrefl (by simp)

/-- Extension of an induced cycle by two vertices. -/
theorem extend_two [Infinite K] (h : Euclidean B) {t : K} {n : ℕ} (hn : 4 ≤ n)
    (hc : HasInducedCycle (formGraph B t) n) : HasInducedCycle (formGraph B t) (n + 2) := by
  have hc' := (hasInducedCycle_iff.mp hc).2
  obtain ⟨-, P, -, hP⟩ := hc
  have e : (formGraph B t).Adj (P ⟨0, by omega⟩) (P ⟨1, by omega⟩) :=
    (hP _ _).mpr (.inl (Nat.mod_eq_of_lt (by change 0 + 1 < n; omega)))
  exact (HasInducedCycle.prism hn (hasInducedCycle_iff.mpr ⟨by omega, .rfl⟩)).mono
    (boxProd_embeds h hc' (edge_embeds e))

theorem square_of_edge [Infinite K] (h : Euclidean B) {t : K} {x y : V}
    (e : (formGraph B t).Adj x y) : HasInducedCycle (formGraph B t) 4 :=
  square.mono (boxProd_embeds h (edge_embeds e) (edge_embeds e))

theorem extend_parity [Infinite K] (h : Euclidean B) {t : K} {n : ℕ} (hn : 4 ≤ n)
    (hc : HasInducedCycle (formGraph B t) n) (k : ℕ) :
    HasInducedCycle (formGraph B t) (n + 2 * k) := by
  induction k with
  | zero => exact hc
  | succ k ih => exact extend_two (n := n + 2 * k) h (by omega) ih

end Product

/-! ## From a triangle to an induced pentagon -/

section Pentagon

/-- Five edges and five non-edges. -/
theorem pentagon_criterion {W : Type*} {G : SimpleGraph W} {a b c d e : W}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
    (ac : a ≠ c ∧ ¬ G.Adj a c) (ad : a ≠ d ∧ ¬ G.Adj a d) (bd : b ≠ d ∧ ¬ G.Adj b d)
    (be : b ≠ e ∧ ¬ G.Adj b e) (ce : c ≠ e ∧ ¬ G.Adj c e) : HasInducedCycle G 5 := by
  have rev {x y : W} (h : x ≠ y ∧ ¬ G.Adj x y) : y ≠ x ∧ ¬ G.Adj y x :=
    ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  refine ⟨by norm_num, ![a, b, c, d, e], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij ab.ne | exact absurd hij ab.ne'
      | exact absurd hij bc.ne | exact absurd hij bc.ne'
      | exact absurd hij cd.ne | exact absurd hij cd.ne'
      | exact absurd hij de.ne | exact absurd hij de.ne'
      | exact absurd hij ea.ne | exact absurd hij ea.ne'
      | exact absurd hij ac.1 | exact absurd hij ac.1.symm
      | exact absurd hij ad.1 | exact absurd hij ad.1.symm
      | exact absurd hij bd.1 | exact absurd hij bd.1.symm
      | exact absurd hij be.1 | exact absurd hij be.1.symm
      | exact absurd hij ce.1 | exact absurd hij ce.1.symm
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact iff_of_false G.irrefl (by decide)
      | exact iff_of_true ab (by decide) | exact iff_of_true ab.symm (by decide)
      | exact iff_of_true bc (by decide) | exact iff_of_true bc.symm (by decide)
      | exact iff_of_true cd (by decide) | exact iff_of_true cd.symm (by decide)
      | exact iff_of_true de (by decide) | exact iff_of_true de.symm (by decide)
      | exact iff_of_true ea (by decide) | exact iff_of_true ea.symm (by decide)
      | exact iff_of_false ac.2 (by decide) | exact iff_of_false (rev ac).2 (by decide)
      | exact iff_of_false ad.2 (by decide) | exact iff_of_false (rev ad).2 (by decide)
      | exact iff_of_false bd.2 (by decide) | exact iff_of_false (rev bd).2 (by decide)
      | exact iff_of_false be.2 (by decide) | exact iff_of_false (rev be).2 (by decide)
      | exact iff_of_false ce.2 (by decide) | exact iff_of_false (rev ce).2 (by decide)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

theorem PolyLine.restrict {q : V → K} (h : PolyLine q) (W : Submodule K V) :
    PolyLine fun v : W => q v :=
  fun v u => h v u

theorem off_line (h : Euclidean B) {p y : V} (hp : p ≠ 0) (hy : ∀ s : K, y ≠ s • p) :
    ∃ v : LinearMap.ker (B p), B y v ≠ 0 := by
  have hpp : B p p ≠ 0 := fun e => hp (h.aniso p e)
  let v := y - (B p y / B p p) • p
  have hv : B p v = 0 := by
    simp only [v, map_sub, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hpp, sub_self]
  refine ⟨⟨v, hv⟩, fun e => hy (B p y / B p p) (sub_eq_zero.mp (h.aniso v ?_))⟩
  change B y v = 0 at e
  change B (y - (B p y / B p p) • p) v = 0
  rw [LinearMap.map_sub₂, LinearMap.map_smul₂, hv, e, smul_zero, sub_zero]

/-- A rotation about the axis `p` can avoid any one prescribed value. -/
theorem defect_proper_axis [Infinite K] (h : Euclidean B)
    (h₃ : ∀ a b, ∃ v, v ≠ 0 ∧ B a v = 0 ∧ B b v = 0) {p d a : V} (hp : p ≠ 0)
    (hd : ∀ s : K, d ≠ s • p) (ha : ∀ s : K, a ≠ s • p) (c : K) :
    ∃ v : LinearMap.ker (B p), defect B d a c v ≠ 0 := by
  by_cases hk : B d d + 2 * B d a + B a a - c = 0
  · obtain ⟨v, hv⟩ := ((PolyLine.linear (B d)).restrict (LinearMap.ker (B p))).common
      ((PolyLine.linear (B a)).restrict _) (off_line h hp hd) (off_line h hp ha)
    refine ⟨v, ?_⟩
    rw [defect, hk, zero_mul, zero_add]
    exact mul_ne_zero (four_ne h) hv
  · obtain ⟨v, hv, h₁, h₂⟩ := h₃ p d
    refine ⟨⟨v, h₁⟩, ?_⟩
    rw [defect, h₂, zero_mul, mul_zero, add_zero]
    exact mul_ne_zero hk fun e => hv (h.aniso v e)

theorem form_neg (x : V) : B (-x) (-x) = B x x := by simp

/-- In dimension at least three every triangle can be opened to an induced pentagon. -/
theorem pentagon_of_triangle [Infinite K] (h : Euclidean B)
    (h₃ : ∀ a b, ∃ v, v ≠ 0 ∧ B a v = 0 ∧ B b v = 0) {t : K} {x y z : V}
    (hxy : (formGraph B t).Adj x y) (hyz : (formGraph B t).Adj y z)
    (hzx : (formGraph B t).Adj z x) : HasInducedCycle (formGraph B t) 5 := by
  obtain ⟨a, b, c, ha, hb, hc, habc, ha', hb', hc'⟩ : ∃ a b c : V, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      a + b + c = 0 ∧ B a a = t ∧ B b b = t ∧ B c c = t :=
    ⟨x - y, y - z, z - x, sub_ne_zero.mpr hxy.1, sub_ne_zero.mpr hyz.1, sub_ne_zero.mpr hzx.1,
      by abel, hxy.2, hyz.2, hzx.2⟩
  obtain ⟨n, hn, hna, hnc⟩ := h₃ a c
  rw [h.symm] at hna hnc
  -- the second summand `u`
  obtain ⟨u, hu, hnu, hu₁, hu₂, hu₃⟩ : ∃ u : V, B u u = t ∧ B n u ≠ 0 ∧
      (∀ j : Fin 2, B (a + u) (a + u) ≠ ![0, t] j) ∧
      (∀ j : Fin 2, B (-b + u) (-b + u) ≠ ![0, t] j) ∧
      (∀ j : Fin 2, B (-c + u) (-c + u) ≠ ![0, t] j) := by
    let D : Fin 3 → V := ![a, -b, -c]
    have hD (i : Fin 3) : D i ≠ 0 := by
      fin_cases i
      exacts [ha, neg_ne_zero.mpr hb, neg_ne_zero.mpr hc]
    let q (i : Option (Fin 3 × Fin 2)) : V → K :=
      i.elim (fun v => B n v * B a v) fun i => defect B (D i.1) a (![0, t] i.2)
    obtain ⟨w, hw⟩ := exists_generic (q := q) (by
        rintro (_ | i)
        exacts [(PolyLine.linear (B n)).mul (.linear (B a)), defect_polyLine _ _ _])
      (by
        rintro (_ | i)
        exacts [two_functionals h hn ha, defect_proper h (hD _) ha _])
    have hw₀ : B n w * B a w ≠ 0 := hw none
    have hw' : w ≠ 0 := fun e => hw₀ (by rw [e, map_zero, zero_mul])
    have hw₁ (i : Fin 3) (j : Fin 2) :
        B (D i + mirror B w a) (D i + mirror B w a) ≠ ![0, t] j :=
      fun e => hw (some (i, j)) ((defect_iff h hw' _ _ _).mpr e)
    refine ⟨mirror B w a, by rw [mirror_form h hw', ha'], ?_, hw₁ 0, hw₁ 1, hw₁ 2⟩
    rw [mirror_apply, map_sub, hna, zero_sub, map_smul, smul_eq_mul, h.symm w a]
    refine neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (mul_ne_zero h.two ?_) ?_) ?_)
    · exact right_ne_zero_of_mul hw₀
    · exact fun e => hw' (h.aniso w e)
    · exact left_ne_zero_of_mul hw₀
  -- the axis `p` and the rotation about it
  let p := a + u
  have hnp : B n p = B n u := by rw [map_add, hna, zero_add]
  have hp : p ≠ 0 := fun e => hu₁ 0 (by change B p p = 0; rw [e, map_zero])
  have hap : ∀ s : K, a ≠ s • p := fun s e => ha (by
    have e' := congrArg (B n) e
    rw [hna, map_smul, smul_eq_mul, hnp, zero_eq_mul, or_iff_left hnu] at e'
    rw [e, e', zero_smul])
  have hcp : ∀ s : K, c ≠ s • p := fun s e => hc (by
    have e' := congrArg (B n) e
    rw [hnc, map_smul, smul_eq_mul, hnp, zero_eq_mul, or_iff_left hnu] at e'
    rw [e, e', zero_smul])
  have hup : ∀ s : K, c - u ≠ s • p := fun s e => hb (by
    have e' := congrArg (B n) e
    rw [map_sub, hnc, zero_sub, map_smul, smul_eq_mul, hnp, neg_eq_neg_one_mul,
      mul_left_inj' hnu] at e'
    rw [← e', neg_one_smul] at e
    have : c + a = 0 := by
      calc c + a = (c - u) + (a + u) := by abel
        _ = 0 := by rw [e]; exact neg_add_cancel p
    calc b = (a + b + c) - (c + a) := by abel
      _ = 0 := by rw [habc, this, sub_zero])
  obtain ⟨v, hvp, hv⟩ : ∃ v : LinearMap.ker (B p), v ≠ 0 ∧ ∀ i j : Fin 2,
      defect B (![c - u, c] i) a (![0, t] j) v ≠ 0 := by
    let q (i : Option (Fin 2 × Fin 2)) (v : LinearMap.ker (B p)) : K :=
      i.elim (B v v) fun i => defect B (![c - u, c] i.1) a (![0, t] i.2) v
    obtain ⟨v, hv⟩ := exists_generic (q := q) (by
        rintro (_ | i)
        exacts [(PolyLine.form B).restrict _, (defect_polyLine _ _ _).restrict _])
      (by
        rintro (_ | ⟨i, j⟩)
        · obtain ⟨v, hv, h₁, -⟩ := h₃ p p
          exact ⟨⟨v, h₁⟩, fun e => hv (h.aniso v e)⟩
        · fin_cases i
          exacts [defect_proper_axis h h₃ hp hup hap _, defect_proper_axis h h₃ hp hcp hap _])
    exact ⟨v, fun e => hv none (by simp [q, e]), fun i j => hv (some (i, j))⟩
  have hv' : (v : V) ≠ 0 := fun e => hvp (Subtype.ext e)
  have hr (i j : Fin 2) : B (![c - u, c] i + mirror B v a) (![c - u, c] i + mirror B v a) ≠
      ![0, t] j := fun e => hv i j ((defect_iff h hv' _ _ _).mpr e)
  have hrp : mirror B v p = p := by
    have : B v p = 0 := by rw [h.symm]; exact v.2
    rw [mirror_apply, this, mul_zero, zero_div, zero_smul, sub_zero]
  have ht : t ≠ 0 := fun e => ha (h.aniso a (ha'.trans e))
  have edge {x y : V} (d : V) (hd : B d d = t) (e : x - y = d) : (formGraph B t).Adj x y := by
    refine ⟨fun hxy => ht ?_, by rw [e, hd]⟩
    rw [← hd, ← e, hxy, sub_self, map_zero]
  have nonedge {x y : V} (d : V) (hd : ∀ j : Fin 2, B d d ≠ ![0, t] j) (e : x - y = d) :
      x ≠ y ∧ ¬ (formGraph B t).Adj x y := by
    refine ⟨fun hxy => hd 0 ?_, fun hxy => hd 1 ?_⟩
    · rw [← e, hxy, sub_self, map_zero]; rfl
    · rw [← e]; exact hxy.2
  have neg {d : V} (hd : ∀ j : Fin 2, B d d ≠ ![0, t] j) : ∀ j : Fin 2, B (-d) (-d) ≠ ![0, t] j :=
    fun j => by rw [form_neg]; exact hd j
  have h₀ : c = -a - b := by
    calc c = (a + b + c) - a - b := by abel
      _ = _ := by rw [habc]; abel
  apply pentagon_criterion (a := 0) (b := mirror B v a) (c := p) (d := u - c) (e := -c)
  · exact edge (-mirror B v a) (by rw [form_neg, mirror_form h hv', ha']) (zero_sub _)
  · refine edge (mirror B v (-u)) (by rw [mirror_form h hv', form_neg, hu]) ?_
    nth_rw 2 [← hrp]
    rw [← map_sub]
    congr 1
    simp only [p]; abel
  · exact edge (-b) (by rw [form_neg, hb']) (by simp only [p, h₀]; abel)
  · exact edge u hu (by abel)
  · exact edge (-c) (by rw [form_neg, hc']) (sub_zero _)
  · exact nonedge (-(a + u)) (neg hu₁) (zero_sub _)
  · exact nonedge (-(-c + u)) (neg hu₃) (by abel)
  · exact nonedge (c - u + mirror B v a) (hr 0) (by abel)
  · exact nonedge (c + mirror B v a) (hr 1) (by abel)
  · exact nonedge (-b + u) hu₂ (by simp only [p, h₀]; abel)

end Pentagon

/-! ## Shortest odd cycles and all lengths -/

open UnitDistanceSpace

section OddGirth
variable {W : Type*} {G : SimpleGraph W}

/-- Consecutively adjacent vertices give walks between any two indices. -/
theorem walk_of_steps {f : ℕ → W} {m : ℕ} (h : ∀ i < m, G.Adj (f i) (f (i + 1))) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ m) : ∃ p : G.Walk (f a) (f b), p.length = b - a := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨.nil, by simp⟩
  | succ b hab ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    exact ⟨p.concat (h b (by omega)), by rw [Walk.length_concat, hp]; omega⟩

/-- A shortest odd cycle has no chord. -/
theorem shortest_odd_cycle {g : ℕ} (hg : oddGirth G = g) : HasInducedCycle G g ∧ Odd g := by
  obtain ⟨v, w, hw, ho, hl⟩ := oddGirth_attained (G := G) (by rw [hg]; simp)
  have hgl : g = w.length := by rw [hg] at hl; exact_mod_cast hl
  subst hgl
  have h3 := hw.three_le_length
  have steps : ∀ i < w.length, G.Adj (w.getVert i) (w.getVert (i + 1)) :=
    fun i hi => w.adj_getVert_succ hi
  have hclose : w.getVert w.length = w.getVert 0 := by simp
  have hmin {u : W} (p : G.Walk u u) (hp : Odd p.length) : w.length ≤ p.length := by
    have := oddGirth_le_of_closed_walk p hp
    rw [hg] at this
    exact_mod_cast this
  have chord {i j : ℕ} (hij : i < j) (hj : j < w.length)
      (h : G.Adj (w.getVert i) (w.getVert j)) : i + 1 = j ∨ (j + 1 = w.length ∧ i = 0) := by
    by_contra hcon
    obtain ⟨p, hp⟩ := walk_of_steps steps hij.le hj.le
    obtain ⟨q, hq⟩ := walk_of_steps steps hj.le le_rfl
    obtain ⟨r, hr⟩ := walk_of_steps steps (Nat.zero_le i) (hij.trans hj).le
    have h₁ := hmin (p.concat h.symm)
    have h₂ := hmin (((q.copy rfl hclose).append r).concat h)
    rw [Walk.length_concat, hp] at h₁
    rw [Walk.length_concat, Walk.length_append, Walk.length_copy, hq, hr] at h₂
    rw [Nat.odd_iff] at h₁ h₂ ho
    omega
  refine ⟨⟨h3, fun i => w.getVert i, fun i j e => ?_, fun i j => ?_⟩, ho⟩
  · exact Fin.ext (hw.getVert_injOn' (by simp; omega) (by simp; omega) e)
  · change G.Adj (w.getVert i) (w.getVert j) ↔ _
    rw [next_iff, next_iff]
    have hi := i.isLt
    have hj := j.isLt
    constructor
    · intro h
      rcases lt_trichotomy i.val j.val with hij | hij | hij
      · have := chord hij hj h
        omega
      · exact absurd h (by rw [hij]; exact G.irrefl)
      · have := chord hij hi h.symm
        omega
    · rintro ((h | ⟨h, h'⟩) | (h | ⟨h, h'⟩))
      · rw [← h]; exact steps _ hi
      · have := steps _ hi
        rwa [h, hclose, ← h'] at this
      · rw [← h]; exact (steps _ hj).symm
      · have := (steps _ hj).symm
        rwa [h, hclose, ← h'] at this

/-- An induced cycle of odd length bounds the odd girth. -/
theorem oddGirth_le_of_induced {n : ℕ} (h : HasInducedCycle G n) (ho : Odd n) :
    oddGirth G ≤ n := by
  obtain ⟨hn, P, -, hP⟩ := h
  have hpos : 0 < n := by omega
  let f (i : ℕ) : W := P ⟨i % n, Nat.mod_lt _ hpos⟩
  obtain ⟨p, hp⟩ := walk_of_steps (G := G) (f := f) (m := n)
    (fun i _ => (hP _ _).mpr (.inl (by simp [Nat.add_mod]))) (Nat.zero_le n) le_rfl
  have e : f n = f 0 := by simp [f]
  have := oddGirth_le_of_closed_walk (p.copy rfl e) (by rw [Walk.length_copy, hp]; exact ho)
  rwa [Walk.length_copy, hp] at this

end OddGirth

section Spectrum
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

theorem same_parity [Infinite K] (h : Euclidean B) {t : K} {n m : ℕ} (hn : 4 ≤ n) (hm : n ≤ m)
    (hp : m % 2 = n % 2) (hc : HasInducedCycle (formGraph B t) n) :
    HasInducedCycle (formGraph B t) m := by
  have := extend_parity h hn hc ((m - n) / 2)
  rwa [show n + 2 * ((m - n) / 2) = m by omega] at this

/-- The lengths of the induced cycles are determined by the odd girth. -/
theorem spectrum [Infinite K] (h : Euclidean B)
    (h₃ : ∀ a b, ∃ v, v ≠ 0 ∧ B a v = 0 ∧ B b v = 0) {t : K} {x y : V}
    (e : (formGraph B t).Adj x y) {n : ℕ} (hn : 3 ≤ n) :
    HasInducedCycle (formGraph B t) n ↔ Even n ∨ oddGirth (formGraph B t) ≤ n := by
  constructor
  · intro hc
    rcases Nat.even_or_odd n with he | ho
    · exact .inl he
    · exact .inr (oddGirth_le_of_induced hc ho)
  intro hc
  rcases Nat.even_or_odd n with he | ho
  · rw [Nat.even_iff] at he
    exact same_parity h le_rfl (by omega) (by omega) (square_of_edge h e)
  have hg := hc.resolve_left (Nat.not_even_iff_odd.mpr ho)
  obtain ⟨g, hg'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hg)
  rw [← hg'] at hg
  have hgn : g ≤ n := by exact_mod_cast hg
  obtain ⟨hcyc, hgo⟩ := shortest_odd_cycle hg'.symm
  rw [Nat.odd_iff] at ho hgo
  have h3 := hcyc.1
  by_cases h4 : 4 ≤ g
  · exact same_parity h h4 hgn (by omega) hcyc
  obtain rfl : g = 3 := by omega
  by_cases hn3 : n = 3
  · rwa [hn3]
  obtain ⟨a, b, c, h₁, h₂, h₃'⟩ := oddGirth_eq_three_iff.mp hg'.symm
  exact same_parity h (by norm_num) (by omega) (by omega) (pentagon_of_triangle h h₃ h₁ h₂ h₃')

end Spectrum

/-! ## Coordinates over an ordered field -/

section Coordinates

/-- Two points of `K ^ d` are joined when their squared distance is `t`. -/
def distanceGraph (K : Type*) [Field K] (d : ℕ) (t : K) : SimpleGraph (Fin d → K) where
  Adj x y := x ≠ y ∧ ∑ i, (x i - y i) ^ 2 = t
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rw [← h.2]; exact Finset.sum_congr rfl fun i _ => by ring⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The standard scalar product as a bilinear form. -/
def dotForm (K : Type*) [Field K] (d : ℕ) : LinearMap.BilinForm K (Fin d → K) :=
  dotProductBilin K K

theorem dotForm_apply {K : Type*} [Field K] {d : ℕ} (x y : Fin d → K) :
    dotForm K d x y = ∑ i, x i * y i := rfl

theorem formGraph_dotForm {K : Type*} [Field K] {d : ℕ} (t : K) :
    formGraph (dotForm K d) t = distanceGraph K d t := by
  ext x y
  change (x ≠ y ∧ dotForm K d (x - y) (x - y) = t) ↔ (x ≠ y ∧ ∑ i, (x i - y i) ^ 2 = t)
  simp only [dotForm_apply, Pi.sub_apply, pow_two]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d n : ℕ} {t : K}

theorem dotForm_euclidean (hd : 2 ≤ d) : Euclidean (dotForm K d) where
  two := two_ne_zero
  symm x y := by simp only [dotForm_apply, mul_comm]
  aniso x h := by
    rw [dotForm_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h
    exact funext fun i => mul_self_eq_zero.mp (h i (Finset.mem_univ i))
  perp a := by
    obtain ⟨v, hv, h₀⟩ := (LinearMap.ker (dotForm K d a)).ne_bot_iff.mp
      (LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega))
    exact ⟨v, h₀, hv⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dotForm_perp (hd : 3 ≤ d) (a b : Fin d → K) :
    ∃ v, v ≠ 0 ∧ dotForm K d a v = 0 ∧ dotForm K d b v = 0 := by
  obtain ⟨v, hv, h₀⟩ := (LinearMap.ker ((dotForm K d a).prod (dotForm K d b))).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega))
  exact ⟨v, h₀, Prod.mk_eq_zero.mp (LinearMap.mem_ker.mp hv)⟩

/-- An induced cycle of length `n ≥ 4` gives an induced cycle of length `n + 2`. -/
theorem extend_by_two (hd : 2 ≤ d) (hn : 4 ≤ n) (h : HasInducedCycle (distanceGraph K d t) n) :
    HasInducedCycle (distanceGraph K d t) (n + 2) := by
  rw [← formGraph_dotForm] at h ⊢
  exact extend_two (dotForm_euclidean hd) hn h

/-- All larger lengths of the same parity. -/
theorem all_of_same_parity (hd : 2 ≤ d) (hn : 4 ≤ n)
    (h : HasInducedCycle (distanceGraph K d t) n) {m : ℕ} (hm : n ≤ m) (hp : m % 2 = n % 2) :
    HasInducedCycle (distanceGraph K d t) m := by
  rw [← formGraph_dotForm] at h ⊢
  exact same_parity (dotForm_euclidean hd) hn hm hp h

/-- Every realized distance has induced cycles of all even lengths from four on. -/
theorem even_cycles (hd : 2 ≤ d) {x y : Fin d → K} (e : (distanceGraph K d t).Adj x y)
    (hn : 4 ≤ n) (hp : Even n) : HasInducedCycle (distanceGraph K d t) n := by
  rw [Nat.even_iff] at hp
  refine all_of_same_parity hd le_rfl ?_ hn (by omega)
  rw [← formGraph_dotForm] at e ⊢
  exact square_of_edge (dotForm_euclidean hd) e

/-- The finite induced subgraphs are closed under Cartesian products. -/
theorem boxProd_isIndContained (hd : 2 ≤ d) {X Y : Type*} [Finite X] [Finite Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (hG : G ⊴ distanceGraph K d t)
    (hH : H ⊴ distanceGraph K d t) : G □ H ⊴ distanceGraph K d t := by
  rw [← formGraph_dotForm] at hG hH ⊢
  exact boxProd_embeds (dotForm_euclidean hd) hG hH

/-- The `k`-dimensional cube: words of length `k` which differ in exactly one position. -/
def cube (k : ℕ) : SimpleGraph (Fin k → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

theorem cube_succ (k : ℕ) : cube (k + 1) ⊴ (⊤ : SimpleGraph Bool) □ cube k := by
  refine ⟨⟨(Fin.consEquiv fun _ => Bool).symm.toEmbedding, fun {x y} => ?_⟩⟩
  rw [boxProd_adj]
  change (x 0 ≠ y 0 ∧ Fin.tail x = Fin.tail y ∨
    hammingDist (Fin.tail x) (Fin.tail y) = 1 ∧ x 0 = y 0) ↔ hammingDist x y = 1
  have e : hammingDist x y = hammingDist (Fin.tail x) (Fin.tail y) +
      (if x 0 ≠ y 0 then 1 else 0) := by
    rw [hammingDist, hammingDist, Fin.card_filter_univ_succ]
    split_ifs
    · congr
    · rw [add_zero]; congr
  rw [e, ← hammingDist_eq_zero (x := Fin.tail x)]
  by_cases h : x 0 = y 0 <;> simp [h]

/-- Every realized distance has induced cubes of every dimension. -/
theorem cubes (hd : 2 ≤ d) {x y : Fin d → K} (e : (distanceGraph K d t).Adj x y) (k : ℕ) :
    cube k ⊴ distanceGraph K d t := by
  induction k with
  | zero =>
    exact ⟨⟨⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩, fun {a b} => by
      rw [Subsingleton.elim a b]; simp⟩⟩
  | succ k ih => exact (cube_succ k).trans (boxProd_isIndContained hd (edge_embeds e) ih)

/-- For a realized distance the lengths of induced cycles are the even numbers from four on
and the odd numbers from the odd girth on. -/
theorem cycle_lengths (hd : 3 ≤ d) {x y : Fin d → K} (e : (distanceGraph K d t).Adj x y)
    (hn : 3 ≤ n) : HasInducedCycle (distanceGraph K d t) n ↔
      Even n ∨ oddGirth (distanceGraph K d t) ≤ n := by
  rw [← formGraph_dotForm] at e ⊢
  exact spectrum (dotForm_euclidean (by omega)) (dotForm_perp hd) e hn

/-- A triangle forces all lengths. -/
theorem all_of_triangle (hd : 3 ≤ d) {x y z : Fin d → K} (h₁ : (distanceGraph K d t).Adj x y)
    (h₂ : (distanceGraph K d t).Adj y z) (h₃ : (distanceGraph K d t).Adj z x) (hn : 3 ≤ n) :
    HasInducedCycle (distanceGraph K d t) n := by
  rw [cycle_lengths hd h₁ hn, oddGirth_eq_three_iff.mpr ⟨x, y, z, h₁, h₂, h₃⟩]
  exact .inr (by exact_mod_cast hn)

end Coordinates

/-! ## The rational graphs of the pentagon files -/

section Rational
open RationalPentagons
variable {t n : ℕ}

/-- The graph of the pentagon files is the three-dimensional rational distance graph. -/
theorem graph_eq (t : ℕ) : graph t = distanceGraph ℚ 3 (t : ℚ) := by
  ext x y
  change (0 < t ∧ RationalPentagons.sq (x - y) = t) ↔ (x ≠ y ∧ ∑ i, (x i - y i) ^ 2 = (t : ℚ))
  have e : ∑ i, (x i - y i) ^ 2 = RationalPentagons.sq (x - y) := by
    simp only [RationalPentagons.sq, RationalPentagons.dot, Pi.sub_apply, pow_two]
  rw [e]
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨Nat.pos_of_ne_zero ?_, h.2⟩⟩
  · rintro rfl
    have := h.2
    simp [RationalPentagons.sq, RationalPentagons.dot] at this
    exact h.1.ne (by exact_mod_cast this)
  · rintro rfl
    refine h.1 (sub_eq_zero.mp ((dotForm_euclidean (K := ℚ) (d := 3) (by norm_num)).aniso _ ?_))
    exact h.2.trans Nat.cast_zero

/-- For a realized distance: even lengths from four on, odd lengths from the odd girth on. -/
theorem graph_cycle_lengths {x y : Point} (e : (graph t).Adj x y) (hn : 3 ≤ n) :
    HasInducedCycle (graph t) n ↔ Even n ∨ oddGirth (graph t) ≤ n := by
  rw [graph_eq] at e ⊢
  exact cycle_lengths le_rfl e hn

/-- A squared distance which is a sum of three rational squares is realized. -/
theorem realized_of_sum (ht : 0 < t) {a b c : ℚ} (h : a ^ 2 + b ^ 2 + c ^ 2 = t) :
    (graph t).Adj ![a, b, c] 0 :=
  ⟨ht, by simp [RationalPentagons.sq, RationalPentagons.dot, Fin.sum_univ_succ, ← h]; ring⟩

theorem realized_of_residue (h4 : t % 4 ≠ 0) (h7 : t % 8 ≠ 7) : ∃ x y, (graph t).Adj x y := by
  obtain ⟨x, y, z, w, hw, h⟩ := three_squares h4 h7
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  refine ⟨_, _, realized_of_sum (by omega) (a := x / w) (b := y / w) (c := z / w) ?_⟩
  have h' : (x : ℚ) ^ 2 + y ^ 2 + z ^ 2 = t * w ^ 2 := by exact_mod_cast h
  field_simp
  linarith

/-- Induced cycles of every even length from four on, for all these integers. -/
theorem even_of_residue (h4 : t % 4 ≠ 0) (h7 : t % 8 ≠ 7) (hn : 4 ≤ n) (hp : Even n) :
    HasInducedCycle (graph t) n := by
  obtain ⟨x, y, e⟩ := realized_of_residue h4 h7
  exact (graph_cycle_lengths e (by omega)).mpr (.inl hp)

/-- A symmetric pentagon without triangles is itself an induced cycle. -/
theorem five_of_symmetric (h : SymmetricFive t)
    (h₃ : ¬ ∃ x y z : Point, (graph t).Adj x y ∧ (graph t).Adj y z ∧ (graph t).Adj z x) :
    HasInducedCycle (graph t) 5 := by
  obtain ⟨P, hP, h, -, -⟩ := h
  have ab : (graph t).Adj (P 0) (P 1) := h 0
  have bc : (graph t).Adj (P 1) (P 2) := h 1
  have cd : (graph t).Adj (P 2) (P 3) := h 2
  have de : (graph t).Adj (P 3) (P 4) := h 3
  have ea : (graph t).Adj (P 4) (P 0) := h 4
  exact pentagon_criterion ab bc cd de ea
    ⟨hP.ne (by decide), fun e => h₃ ⟨_, _, _, ab, bc, e.symm⟩⟩
    ⟨hP.ne (by decide), fun e => h₃ ⟨_, _, _, e, de, ea⟩⟩
    ⟨hP.ne (by decide), fun e => h₃ ⟨_, _, _, bc, cd, e.symm⟩⟩
    ⟨hP.ne (by decide), fun e => h₃ ⟨_, _, _, ab, e, ea⟩⟩
    ⟨hP.ne (by decide), fun e => h₃ ⟨_, _, _, cd, de, e.symm⟩⟩

/-- A symmetric pentagon gives induced cycles of all lengths from four on. -/
theorem all_of_symmetric (h : SymmetricFive t) (hn : 4 ≤ n) : HasInducedCycle (graph t) n := by
  have hg := girth_le_of_symmetric h
  obtain ⟨P, -, h, -, -⟩ := h
  rw [graph_cycle_lengths (h 0) (by omega)]
  rcases Nat.even_or_odd n with he | ho
  · exact .inl he
  · rw [Nat.odd_iff] at ho
    exact .inr (hg.trans (by exact_mod_cast (by omega : 5 ≤ n)))

/-- Without triangles these are all lengths. -/
theorem symmetric_lengths (h : SymmetricFive t)
    (h₃ : ¬ ∃ x y z : Point, (graph t).Adj x y ∧ (graph t).Adj y z ∧ (graph t).Adj z x) :
    HasInducedCycle (graph t) n ↔ 4 ≤ n := by
  refine ⟨fun hc => ?_, all_of_symmetric h⟩
  by_contra hn
  obtain rfl : n = 3 := by have := hc.1; omega
  obtain ⟨-, P, -, hP⟩ := hc
  exact h₃ ⟨P 0, P 1, P 2, (hP 0 1).mpr (by decide), (hP 1 2).mpr (by decide),
    (hP 2 0).mpr (by decide)⟩

/-- Odd girth five: the induced cycles have exactly the lengths from four on. -/
theorem lengths_of_oddGirth_five (hg : oddGirth (graph t) = 5) :
    HasInducedCycle (graph t) n ↔ 4 ≤ n := by
  obtain ⟨x, y, e⟩ : ∃ x y, (graph t).Adj x y := by
    obtain ⟨-, P, -, hP⟩ := (shortest_odd_cycle (g := 5) hg).1
    exact ⟨P 0, P 1, (hP 0 1).mpr (by decide)⟩
  constructor
  · intro hc
    have := (graph_cycle_lengths e hc.1).mp hc
    have h3 := hc.1
    rw [hg] at this
    rcases this with h | h
    · rw [Nat.even_iff] at h; omega
    · have : 5 ≤ n := by exact_mod_cast h
      omega
  · intro hn
    rw [graph_cycle_lengths e (by omega), hg]
    rcases Nat.even_or_odd n with h | h
    · exact .inl h
    · rw [Nat.odd_iff] at h
      exact .inr (by exact_mod_cast (by omega : 5 ≤ n))

end Rational

end InducedCycles
