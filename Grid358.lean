import EuclideanSpectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Bounds.Defs

/-!
# Bisectors versus reflection at squared distance 358

All coordinates here are integer numerators on the grid with denominator D.
The first two theorems check the two explicit rows in Examples/denominators.tsv.
The final two theorems minimize D over all five-tuples of numerator triples.
Only the triangle obstruction uses the base project's rational distance graph.
-/

namespace Grid358

abbrev V := ℤ × ℤ × ℤ

def dot (a b : V) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def sq (a : V) : ℤ := dot a a
def n (D : ℕ) : ℤ := 358 * (D : ℤ)^2

/-- The actual coordinates are the integer triples divided by D. -/
def Cycle (D : ℕ) (P : Fin 5 → V) : Prop :=
  (∀ i j, P i = P j → i = j) ∧ ∀ i, sq (P (i+1) - P i) = n D

/-- Each of the ten unordered pairs has the prescribed distance exactly when consecutive. -/
def Induced (D : ℕ) (P : Fin 5 → V) : Prop :=
  ∀ i j, sq (P j - P i) = n D ↔ i+1 = j ∨ j+1 = i

/-- Joe and Noble, Step 1. Double the midpoint distances to keep the entries integral. -/
def JN (P : Fin 5 → V) : Prop :=
  sq (P 2 - P 0) = sq (P 2 - P 4) ∧
  sq (P 1 + P 3 - (2 : ℤ) • P 0) = sq (P 1 + P 3 - (2 : ℤ) • P 4)

/-- Reflection through the perpendicular bisector, with the denominator cleared. -/
def Mirror (P : Fin 5 → V) : Prop :=
  let e := P 4 - P 0
  ∀ i, sq e • (P (4-i) - P i) = (sq e - 2 * dot e (P i - P 0)) • e

def thirds : Fin 5 → V :=
  ![(0,0,0), (37,-43,2), (15,4,25), (62,-18,48), (19,19,50)]

def over33 : Fin 5 → V :=
  ![(0,0,0), (209,209,-550), (199,378,51), (704,704,220), (297,297,462)]

/-- All cyclic shifts in both orientations fail the reflection test. -/
theorem thirds_checked :
    Cycle 3 thirds ∧ Induced 3 thirds ∧ JN thirds ∧
      ∀ r : Fin 5, ¬ Mirror (fun i => thirds (r+i)) ∧ ¬ Mirror (fun i => thirds (r-i)) := by
  unfold Cycle Induced JN Mirror
  decide +kernel

/-- At denominator 33 both tests pass, with the same labeling. -/
theorem over33_checked :
    Cycle 33 over33 ∧ Induced 33 over33 ∧ JN over33 ∧ Mirror over33 := by
  unfold Cycle Induced JN Mirror
  decide +kernel


private theorem flip (x y : V) : dot x y = dot y x := by simp [dot, mul_comm]

private theorem add (x y z : V) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, add_left_comm, add_assoc]

private theorem sub (x y z : V) : dot x (y-z) = dot x y - dot x z := by
  simp [dot, mul_sub]
  ring

private theorem scale (x y : V) (r : ℤ) : dot x (r • y) = r * dot x y := by
  simp [dot, mul_add, mul_left_comm]

private theorem sq_sub (x y : V) : sq (x-y) = sq x + sq y - 2*dot x y := by
  rw [sq, sub, flip _ x, flip _ y, sub, sub, flip y x, sq, sq]
  ring

private theorem sq_add (x y : V) : sq (x+y) = sq x + sq y + 2*dot x y := by
  rw [sq, add, flip _ x, flip _ y, add, add, flip y x, sq, sq]
  ring

private theorem sq_nonnegV (x : V) : 0 ≤ sq x :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private def det (x y z : V) : ℤ :=
  x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) +
  x.2.1 * (y.2.2 * z.1 - y.1 * z.2.2) + x.2.2 * (y.1 * z.2.1 - y.2.1 * z.1)

private theorem gram (x y z : V) :
    det x y z ^ 2 = sq x * (sq y * sq z - dot y z ^ 2) -
      dot x y ^ 2 * sq z - dot x z ^ 2 * sq y + 2 * dot x y * dot x z * dot y z := by
  unfold det sq dot
  ring

-- The steps in order are f, g, l, k, -e. Both bisectors give the two equalities
-- of dot products below. Keeping only these constraints strengthens the lower bounds.
private structure Frame (D : ℕ) where
  e : V
  f : V
  k : V
  g : V
  l : V
  he : sq e = n D
  hf : sq f = n D
  hk : sq k = n D
  hg : sq g = n D
  hl : sq l = n D
  close : f + k + (g + l) = e
  ef : dot e f = dot e k
  eg : dot e g = dot e l

variable {D : ℕ}

private def Frame.swap (w : Frame D) : Frame D :=
  ⟨w.e, w.g, w.l, w.f, w.k, w.he, w.hg, w.hl, w.hf, w.hk,
    (add_comm _ _).trans w.close, w.eg, w.ef⟩

private def Frame.x (w : Frame D) := dot w.e w.f
private def Frame.y (w : Frame D) := dot w.e w.g
private def Frame.h (w : Frame D) := dot w.f w.k
private def Frame.j (w : Frame D) := dot w.g w.l

-- This extra identity follows when the reflection carries P₁ to P₃.
private def Frame.axial (w : Frame D) : Prop := n D * (n D + w.h) = 2 * w.x^2

private theorem Frame.xy (w : Frame D) : 2 * (w.x + w.y) = n D :=
  have h := (congrArg (dot w.e) w.close).trans w.he
  by
    rw [add, add, add, ← w.ef, ← w.eg] at h
    simpa [Frame.x, Frame.y, two_mul, add_add_add_comm] using h

private theorem Frame.hj (w : Frame D) : w.h - w.j = w.x - w.y :=
  have u := congrArg sq (sub_eq_of_eq_add' w.close.symm)
  by
    rw [sq_sub, w.he, sq_add, w.hf, w.hk, add, ← w.ef, sq_add, w.hg, w.hl] at u
    change n D + (n D + n D + 2 * w.h) - 2 * (w.x + w.x) = n D + n D + 2 * w.j at u
    linarith only [u, w.xy]

private theorem Frame.swap_axial (w : Frame D) (hw : w.axial) : w.swap.axial :=
  have hh : n D * (n D + w.h) = 2 * w.x^2 := hw
  show n D * (n D + w.j) = 2 * w.y^2 from by
    linear_combination hh - n D * w.hj + (w.x - w.y) * w.xy

private theorem Frame.gram_eq (w : Frame D) :
    det w.e w.f w.k ^ 2 = (n D - w.h) * (n D * (n D + w.h) - 2 * w.x^2) := by
  rw [gram, w.he, w.hf, w.hk, ← w.ef, Frame.x, Frame.h]
  ring

private theorem dot_bound {x y : V} {s : ℤ} (hx : sq x = s) (hy : sq y = s) :
    -s ≤ dot x y ∧ dot x y ≤ s :=
  have u := sq_nonnegV (x-y)
  have v := sq_nonnegV (x+y)
  by
    rw [sq_sub, hx, hy] at u
    rw [sq_add, hx, hy] at v
    omega

-- The two prime factors are distinct.
private theorem div358 {z : ℤ} (h : 358 ∣ z ^ 2) : 358 ∣ z :=
  have ht : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hp : Prime (179 : ℤ) := Nat.prime_iff_prime_int.mp (show Nat.Prime 179 by norm_num)
  have ha := ht.dvd_of_dvd_pow ((show (2 : ℤ) ∣ 358 from ⟨179, rfl⟩).trans h)
  have hb := hp.dvd_of_dvd_pow ((show (179 : ℤ) ∣ 358 from ⟨2, rfl⟩).trans h)
  by omega

private theorem unscale {x d r : ℤ} (hd : 0 < d) (he : x ^ 2 = 358 * d^2 * r) :
    ∃ z : ℤ, x = 358 * d * z ∧ r = 358 * z^2 :=
  have hdv : d ∣ x := (Int.pow_dvd_pow_iff (n := 2) (by decide)).mp
    (he.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left (d^2) 358) r)
  let ⟨y, hy⟩ := hdv
  have hh : y ^ 2 = 358 * r := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
    rw [← mul_pow, ← hy, he, mul_comm 358 (d^2), mul_assoc]
  let ⟨z, hz⟩ := div358 (show 358 ∣ y^2 from ⟨r, hh⟩)
  have hx : x = 358 * d * z := by rw [hy, hz, mul_left_comm, mul_assoc]
  have hr : r = 358 * z^2 := by
    rw [hz, mul_pow] at hh
    omega
  ⟨z, hx, hr⟩

-- The height along e determines an integer a and the norm of f-k.
private theorem Frame.project (w : Frame D) (hd : 0 < (D : ℤ)) (ha : w.axial) :
    ∃ a : ℤ, 2 * w.x = 358 * D * a ∧ sq (w.f - w.k) = 358 * (4 * (D : ℤ)^2 - a^2) :=
  have hh : n D * (n D + w.h) = 2 * w.x^2 := ha
  have eq : (2 * w.x)^2 = n D * (2 * (n D + w.h)) := by linear_combination -2 * hh
  let ⟨a, hx, hr⟩ := unscale hd eq
  have h : sq (w.f - w.k) = 358 * (4 * (D : ℤ)^2 - a^2) := by
    rw [sq_sub, w.hf, w.hk, ← Frame.h]
    unfold n at hr ⊢
    linear_combination -hr
  ⟨a, hx, h⟩

-- Apply squarefreeness twice to the determinant of e, f-k, g-l.
private theorem represent {d A B c t : ℤ} (hd : 0 < d)
    (h : t^2 = 358 * d^2 * (358*A * (358*B) - c^2)) :
    ∃ q z : ℤ, A * B = q^2 + 358*z^2 :=
  let ⟨y, _, hy⟩ := unscale hd h
  have hc : 358 ∣ c := div358 ⟨358*A*B-y^2, by linear_combination -hy⟩
  let ⟨q, hq⟩ := hc
  have hu : 358*A*B - 358*q^2 = y^2 := by
    linarith only [hy, congrArg (fun u : ℤ => u^2) hq]
  let ⟨z, hz⟩ := div358 (show 358 ∣ y^2 from ⟨A*B-q^2, by linear_combination -hu⟩)
  have he : A * B = q^2 + 358*z^2 := by
    linarith only [hu, congrArg (fun u : ℤ => u^2) hz]
  ⟨q, z, he⟩

private def make {P : Fin 5 → V} (hc : Cycle D P)
    (h₁ : dot (P 4 - P 0) (P 1 - P 0) = dot (P 4 - P 0) (P 4 - P 3))
    (h₂ : dot (P 4 - P 0) (P 2 - P 0) = dot (P 4 - P 0) (P 4 - P 2)) : Frame D :=
  have he : sq (P 4 - P 0) = n D := by
    simpa only [sq_sub, flip (P 0) (P 4), add_comm (sq (P 0))] using
      (show sq (P 0 - P 4) = n D from hc.2 4)
  have eg : dot (P 4 - P 0) (P 2 - P 1) = dot (P 4 - P 0) (P 3 - P 2) := by
    simp only [sub] at h₁ h₂ ⊢
    omega
  ⟨P 4 - P 0, P 1 - P 0, P 4 - P 3, P 2 - P 1, P 3 - P 2,
    he, hc.2 0, hc.2 3, hc.2 1, hc.2 2, by abel, h₁, eg⟩

private theorem frame_jn {P : Fin 5 → V} (hc : Cycle D P) (hj : JN P) : Nonempty (Frame D) :=
  have u := hj.2
  have v := hj.1
  have h₁ : dot (P 4 - P 0) (P 1 - P 0) = dot (P 4 - P 0) (P 4 - P 3) := by
    simp [sq, dot] at u ⊢
    linarith only [u]
  have h₂ : dot (P 4 - P 0) (P 2 - P 0) = dot (P 4 - P 0) (P 4 - P 2) := by
    simp [sq, dot] at v ⊢
    linear_combination v
  ⟨make hc h₁ h₂⟩

private theorem reflect {e f k : V} (hn : sq e ≠ 0)
    (h : sq e • (e - f - k) = (sq e - 2 * dot e f) • e) :
    dot e f = dot e k ∧ sq e * (sq f + dot f k) = 2 * dot e f ^ 2 :=
  have p (u : V) : sq e * (dot u e - dot u f - dot u k) =
      (sq e - 2 * dot e f) * dot u e := by
    simpa only [scale, sub] using congrArg (dot u) h
  have h₁ : dot e f = dot e k := by
    apply mul_left_cancel₀ hn
    linarith only [show sq e * (sq e - dot e f - dot e k) =
      (sq e - 2*dot e f) * sq e from p e]
  have h₂ : sq e * (sq f + dot f k) = 2 * dot e f ^ 2 := by
    have q := p f
    rw [flip f e, ← sq] at q
    linear_combination -q
  ⟨h₁, h₂⟩

private theorem frame_mirror {P : Fin 5 → V} (hd : 0 < D) (hc : Cycle D P) (hm : Mirror P) :
    ∃ w : Frame D, w.axial :=
  have he : sq (P 4 - P 0) = n D := by
    simpa only [sq_sub, flip (P 0) (P 4), add_comm (sq (P 0))] using
      (show sq (P 0 - P 4) = n D from hc.2 4)
  have hn : sq (P 4 - P 0) ≠ 0 := he.symm ▸
    (show n D ≠ 0 from mul_ne_zero (by decide) (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hd.ne')))
  have pair (i : Fin 5) := reflect (f := P i - P 0) (k := P 4 - P (4-i)) hn
    (by simpa only [show P 4 - P 0 - (P i - P 0) - (P 4 - P (4-i)) = P (4-i) - P i by abel]
      using hm i)
  have ax := (pair 1).2
  have hf : sq (P 1 - P 0) = n D := hc.2 0
  ⟨make hc (pair 1).1 (pair 2).1, by
    rw [he, hf] at ax
    exact ax⟩

private def qv (v : V) : RationalPentagons.Point := ![v.1, v.2.1, v.2.2]

private theorem adj {v w : V} (hd : 0 < D) (h : sq (v - w) = n D) :
    (RationalPentagons.graph (358 * D^2)).Adj (qv v) (qv w) :=
  have hs : RationalPentagons.sq (qv v - qv w) = ((358 * D^2 : ℕ) : ℚ) := by
    simp [qv, RationalPentagons.sq, RationalPentagons.dot, Fin.sum_univ_three]
    exact_mod_cast h
  ⟨Nat.mul_pos (by decide) (pow_pos hd 2), hs⟩

-- A half-height would give an equilateral triangle at squared length 358 D².
private theorem nohalf {e f : V} (ho : Odd D) (he : sq e = n D) (hf : sq f = n D)
    (ht : 2 * dot e f = n D) : False :=
  have h4 : 358 * D^2 % 4 = 2 := by
    have := Nat.odd_iff.mp (ho.pow (n := 2))
    omega
  have hs : Squarefree (358 : ℕ) := (Nat.squarefree_mul_iff (m := 2) (n := 179)).mpr
    ⟨by decide, Nat.prime_two.squarefree, (show Nat.Prime 179 by norm_num).squarefree⟩
  have hr := (RationalPentagons.squarefree_part h4 (Nat.mul_comm (D^2) 358) hs).mpr
    ⟨179, by norm_num, ⟨89, rfl⟩, rfl, ⟨2, rfl⟩⟩
  have h : sq (e-f) = n D := by rw [sq_sub, he, hf, ht, add_sub_cancel_right]
  have h₁ := adj (v := e) (w := 0) ho.pos (by simpa only [sub_zero] using he)
  have h₂ := adj (v := f) (w := 0) ho.pos (by simpa only [sub_zero] using hf)
  RationalPentagons.triangle_free hr ⟨_, _, _, adj ho.pos h, h₂, h₁.symm⟩

private theorem noNegHalf {e f : V} (ho : Odd D) (he : sq e = n D) (hf : sq f = n D)
    (ht : 2 * dot e f = -n D) : False :=
  have hh : sq (e+f) = n D := by rw [sq_add, he, hf, ht, add_neg_cancel_right]
  have ht' : 2 * dot e (e+f) = n D := by
    rw [add, ← sq, he, mul_add, ht]
    omega
  nohalf ho he hh ht'

-- Even denominators can be halved, simultaneously for all steps.
private def halfV (x : V) : V := (x.1 / 2, x.2.1 / 2, x.2.2 / 2)

private theorem n_twice (d : ℕ) : n (2*d) = 4 * n d := by
  simp [n, mul_pow, mul_left_comm]

private theorem mod4 (a : ℤ) :
    a*a % 4 = 0 ∧ a%2 = 0 ∨ a*a % 4 = 1 := by
  rw [Int.mul_emod]
  have hr : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> omega

private theorem twice_half {x : V} (hx : sq x = n (2*D)) : (2 : ℤ) • halfV x = x :=
  have h : sq x % 4 = 0 := by rw [hx, n_twice, Int.mul_emod_right]
  have h₁ := mod4 x.1
  have h₂ := mod4 x.2.1
  have h₃ := mod4 x.2.2
  by
    simp [sq, dot, Prod.ext_iff, halfV] at h ⊢
    omega

private theorem half_dot {x y : V} (hx : sq x = n (2*D)) (hy : sq y = n (2*D)) :
    dot x y = 4 * dot (halfV x) (halfV y) := calc
  dot x y = dot ((2 : ℤ) • halfV x) ((2 : ℤ) • halfV y) :=
    congrArg₂ dot (twice_half hx).symm (twice_half hy).symm
  _ = 4 * dot (halfV x) (halfV y) := by
    rw [scale, flip, scale, flip, ← mul_assoc]
    rfl

private theorem half_norm {x : V} (hx : sq x = n (2*D)) : sq (halfV x) = n D :=
  mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    ((half_dot hx hx).symm.trans (hx.trans (n_twice D)))

private theorem Frame.halve (w : Frame (2*D)) : ∃ v : Frame D, (w.axial → v.axial) :=
  have close : halfV w.f + halfV w.k + (halfV w.g + halfV w.l) = halfV w.e := by
    apply smul_right_injective V (show (2 : ℤ) ≠ 0 by decide)
    simp only [smul_add, twice_half w.he, twice_half w.hf, twice_half w.hk,
      twice_half w.hg, twice_half w.hl, w.close]
  have eq {x y : V} (hx : sq x = n (2*D)) (hy : sq y = n (2*D))
      (h : dot w.e x = dot w.e y) : dot (halfV w.e) (halfV x) = dot (halfV w.e) (halfV y) :=
    mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      ((half_dot w.he hx).symm.trans (h.trans (half_dot w.he hy)))
  let v : Frame D := ⟨halfV w.e, halfV w.f, halfV w.k, halfV w.g, halfV w.l,
    half_norm w.he, half_norm w.hf, half_norm w.hk, half_norm w.hg, half_norm w.hl,
    close, eq w.hf w.hk w.ef, eq w.hg w.hl w.eg⟩
  have ha (hw : w.axial) : n D * (n D + dot (halfV w.f) (halfV w.k)) =
      2 * dot (halfV w.e) (halfV w.f) ^ 2 := by
    rw [Frame.axial, Frame.x, Frame.h, half_dot w.hf w.hk, half_dot w.he w.hf, n_twice] at hw
    linarith only [hw]
  ⟨v, ha⟩

-- Exact square tests. A bit filter discards impossible residues before taking square roots.
-- The lemma sq_bit checks the mask on every residue, so the mask need not be trusted.
private def squareTest (r : ℤ) : Bool :=
  let v := r.toNat
  decide (0 ≤ r) && (144680414395695635 : ℕ).testBit (v % 64) && (v.sqrt^2 == v)

private def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p k && allBelow p k

private theorem allBelow_ok (p : ℕ → Bool) : ∀ n, allBelow p n = true → ∀ i < n, p i = true
  | 0, _, i, hi => (Nat.not_lt_zero i hi).elim
  | k + 1, h, i, hi =>
    let ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (allBelow_ok p k hr i) (fun e => e.symm ▸ hl)

-- The larger height x lies between 90 and 358. The cases 179 and 358 force triangles.
-- Writing u = 358 - h gives 358 - j = u + 2x - 179.
private def jnCheck (i : ℕ) : Bool :=
  let x : ℤ := i + 90
  (x == 179) || allBelow (fun u =>
    let r := 358 * (716 - (u : ℤ)) - 2 * x^2
    !(squareTest (u * r) && squareTest ((u + 2*x - 179) * r))) (716 - 2*i)

-- Here x indexes the integer a = x + 1 - d, so -d < a ≤ d/2.
private def reject (n : ℕ) : Bool :=
  allBelow (fun z =>
    let r := n - 358 * z^2
    (358 * z^2 > n : Bool) || (r.sqrt^2 != r)) (n.sqrt / 18 + 1)

private def test (d : ℕ) : Bool :=
  allBelow (fun x =>
    let a := (x + 1 : ℤ) - d
    let b := (d : ℤ) - a
    reject (((4 * (d : ℤ)^2 - a^2) * (4 * (d : ℤ)^2 - b^2)).toNat)) (d + d / 2)

private theorem reject_sound {n : ℕ} (h : reject n = true) (q z : ℕ)
    (eq : n = q^2 + 358*z^2) : False :=
  have le : 358*z^2 ≤ n := eq.symm ▸ Nat.le_add_left _ _
  have zle : z < n.sqrt / 18 + 1 := Nat.lt_succ_of_le <|
    (Nat.le_div_iff_mul_le (Nat.succ_pos 17)).mpr <| Nat.le_sqrt'.mpr <| calc
      (z * 18)^2 = z^2 * 18^2 := Nat.mul_pow _ _ _
      _ = 324 * z^2 := Nat.mul_comm _ _
      _ ≤ 358 * z^2 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ n := le
  have f := allBelow_ok _ _ h z zle
  have v : n - 358*z^2 = q^2 :=
    (congrArg (· - 358*z^2) eq).trans (Nat.add_sub_cancel _ _)
  have wrong := (Bool.or_eq_true_iff.mp f).resolve_left
    (fun u => (Nat.not_lt_of_le le) (of_decide_eq_true u))
  (bne_iff_ne.mp wrong) ((congrArg (fun r : ℕ => r.sqrt^2) v).trans
    ((congrArg (· ^ 2) (Nat.sqrt_eq' q)).trans v.symm))

private theorem sq_bit (x : ℕ) :
    (144680414395695635 : ℕ).testBit (x^2 % 64) = true :=
  have tab : ∀ i : Fin 64, (144680414395695635 : ℕ).testBit (i.val^2 % 64) = true := by
    decide +kernel
  by simpa only [Nat.pow_mod x 2 64] using tab ⟨x%64, Nat.mod_lt _ (by decide)⟩

private theorem cast_sq (z : ℤ) : ((z.natAbs^2 : ℕ) : ℤ) = z^2 := by
  simp [pow_two]

private theorem square_true (x : ℤ) : squareTest (x^2) = true :=
  have he : (x^2).toNat = x.natAbs^2 := congrArg Int.toNat (cast_sq x).symm
  by simp only [squareTest, decide_eq_true (sq_nonneg x), he, sq_bit, Nat.sqrt_eq',
    beq_self_eq_true, Bool.true_and]

private theorem reduce_test {a q z : ℤ} (h : test D = true)
    (ha : -(D : ℤ) < a) (hb : 2*a ≤ D)
    (eq : (4*(D : ℤ)^2-a^2)*(4*(D : ℤ)^2-(D-a)^2) = q^2+358*z^2) : False :=
  let i := (a+D-1).toNat
  have hi : i < D + D/2 := by omega
  have hh : (i+1 : ℤ) - D = a := by omega
  have hv := allBelow_ok _ _ h i hi
  by
    dsimp only at hv
    rw [hh, eq, ← cast_sq q, ← cast_sq z] at hv
    exact reject_sound hv q.natAbs z.natAbs (by norm_cast)

private theorem Frame.noMirror (w : Frame D) (ho : Odd D) (h : test D = true)
    (ord : w.x ≤ w.y) (hw : w.axial) : False :=
  have hd : 0 < (D : ℤ) := Int.natCast_pos.mpr ho.pos
  have hp := mul_pos (show (0 : ℤ) < 358 by decide) hd
  let ⟨a, hx, hf⟩ := w.project hd hw
  let ⟨b, hy, hg⟩ := w.swap.project hd (w.swap_axial hw)
  have hy' : 2 * w.y = 358 * D * b := hy
  have xy : 2 * (w.x + w.y) = 358 * (D : ℤ)^2 := w.xy
  have eq : a + b = D := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination xy - hx - hy'
  have h₁ : -(D : ℤ) < a := by
    have le : w.y ≤ n D := (dot_bound w.he w.hg).2
    have ne : 2*w.x ≠ -n D := noNegHalf ho w.he w.hf
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [← hx, mul_neg, mul_assoc, ← pow_two, ← n]
    exact lt_of_le_of_ne (by linarith only [w.xy, le]) ne.symm
  have h₂ : 2*a ≤ D := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hx, xy, ord]
  have hdet : det w.e (w.f-w.k) (w.g-w.l) ^ 2 =
      n D * (358*(4*(D : ℤ)^2-a^2) * (358*(4*(D : ℤ)^2-b^2)) -
        dot (w.f-w.k) (w.g-w.l) ^ 2) := by
    rw [gram, w.he, hf, show sq (w.g-w.l) = 358 * (4*(D : ℤ)^2-b^2) from hg,
      sub w.e, sub w.e, w.ef, w.eg]
    simp
  let ⟨q, z, heq⟩ := represent hd hdet
  reduce_test h h₁ h₂ (q := q) (z := z) (by rwa [show (D : ℤ) - a = b by omega])

-- Two integral determinants would both have to be squares in this range.
private theorem rejectJN (checked : ∀ i : Fin 268, jnCheck i.val = true)
    {x h p q : ℤ} (lo : 90 ≤ x) (hi : x ≤ 357) (ne : x ≠ 179)
    (hu : 2*x-537 ≤ h) (hl : h ≤ 358)
    (hs : (358-h) * (358*(358+h)-2*x^2) = p^2)
    (ht : (358-h+2*x-179) * (358*(358+h)-2*x^2) = q^2) : False :=
  let i := (x-90).toNat
  let u := (358-h).toNat
  have ii : i < 268 := by omega
  have ix : (i : ℤ) + 90 = x := by omega
  have iu : (u : ℤ) = 358-h := by omega
  have ub : u < 716-2*i := by omega
  have ok : jnCheck i = true := checked ⟨i, ii⟩
  have all := (Bool.or_eq_true_iff.mp ok).resolve_left
    (fun e => ne (ix.symm.trans (beq_iff_eq.mp e)))
  have bad := allBelow_ok _ _ all u ub
  by
    dsimp only at bad
    simp only [ix, iu, show 716-(358-h) = 358+h by omega, hs, ht, square_true,
      Bool.true_and, Bool.not_true, Bool.false_eq_true] at bad

private theorem Frame.noUnit (w : Frame 1) (checked : ∀ i : Fin 268, jnCheck i.val = true)
    (ord : w.y ≤ w.x) : False :=
  have xy : 2*(w.x+w.y) = 358 := w.xy
  have hj := w.hj
  have xb : w.x ≤ 358 := (dot_bound w.he w.hf).2
  have hb : w.h ≤ 358 := (dot_bound w.hf w.hk).2
  have jb : -358 ≤ w.j := (dot_bound w.hg w.hl).1
  have ne : 2*w.x ≠ 358 := nohalf (show Odd 1 from ⟨0, rfl⟩) w.he w.hf
  have ne' : 2*w.y ≠ -358 := noNegHalf (show Odd 1 from ⟨0, rfl⟩) w.he w.hg
  have hs : (358-w.h) * (358*(358+w.h)-2*w.x^2) = det w.e w.f w.k ^ 2 := w.gram_eq.symm
  have ht : (358-w.h+2*w.x-179) * (358*(358+w.h)-2*w.x^2) = det w.e w.g w.l ^ 2 := calc
    _ = (358-w.j) * (358*(358+w.j)-2*w.y^2) := by
      rw [show w.y = 179-w.x by omega, show w.j = w.h + 179-2*w.x by omega]
      ring
    _ = _ := w.swap.gram_eq.symm
  rejectJN checked (by omega) (by omega) (by omega) (by omega) hb hs ht

private theorem odd_limits (checked : ∀ i : Fin 268, jnCheck i.val = true)
    (small : ∀ i : Fin 16, test (2 * i.val + 1) = true)
    (w : Frame D) (ho : Odd D) : 3 ≤ D ∧ (w.axial → 33 ≤ D) :=
  have hr := Nat.odd_iff.mp ho
  have nu (v : Frame 1) : False :=
    (le_total v.y v.x).elim (v.noUnit checked) (v.swap.noUnit checked)
  have dn : D ≠ 1 := fun e => nu (e ▸ w)
  have mirror (hw : w.axial) (lt : D < 33) : False :=
    have ii : D / 2 < 16 := by omega
    have eq : 2 * (D/2) + 1 = D := by omega
    have result : test D = true :=
      (congrArg test eq).symm.trans (small ⟨D/2, ii⟩)
    (le_total w.x w.y).elim (fun h => w.noMirror ho result h hw)
      (fun h => w.swap.noMirror ho result h (w.swap_axial hw))
  ⟨by omega, fun hw => le_of_not_gt (mirror hw)⟩

private theorem descend (checked : ∀ i : Fin 268, jnCheck i.val = true)
    (small : ∀ i : Fin 16, test (2 * i.val + 1) = true)
    (D : ℕ) : 0 < D → ∀ w : Frame D, 3 ≤ D ∧ (w.axial → 33 ≤ D) :=
  Nat.strongRecOn (motive := fun d => 0 < d → ∀ w : Frame d, 3 ≤ d ∧ (w.axial → 33 ≤ d))
    D fun d ih hd w =>
    (Nat.even_or_odd d).elim (fun he =>
      have step (k : ℕ) (h : d = 2*k) : 3 ≤ d ∧ (w.axial → 33 ≤ d) := by
        subst d
        exact
          let ⟨v, h⟩ := w.halve
          let ⟨lo, hi⟩ := ih k (by omega) (by omega) v
          ⟨by omega, fun ha => (hi (h ha)).trans (by omega)⟩
      let ⟨k, hk⟩ := even_iff_two_dvd.mp he
      step k hk) (odd_limits checked small w)


-- Reduce in small independent batches to bound the kernel's working memory.
private theorem small_odd (i : Fin 16) : test (2 * i.val + 1) = true := by
  fin_cases i <;> decide +kernel

-- Allow the time for all sixteen kernel checks within this one declaration.
set_option maxHeartbeats 2500000 in
private theorem batch (b : Fin 16) :
    ∀ j : Fin 17, 17*b.val+j.val < 268 → jnCheck (17*b.val+j.val) = true := by
  fin_cases b <;> decide +kernel

private theorem unit_check (i : Fin 268) : jnCheck i.val = true :=
  have h : 17*(i.val/17) + i.val%17 = i.val := by omega
  have ok := batch ⟨i.val/17, by omega⟩ ⟨i.val%17, Nat.mod_lt _ (by decide)⟩
    (show 17*(i.val/17) + i.val%17 < 268 by omega)
  (congrArg jnCheck h).symm.trans ok

private theorem limits (D : ℕ) (hd : 0 < D) (w : Frame D) :
    3 ≤ D ∧ (w.axial → 33 ≤ D) :=
  descend unit_check small_odd D hd w

/-- Minimize over all integer numerators, with no specified first point or orientation. -/
theorem jn_minimum :
    IsLeast {D : ℕ | 0 < D ∧ ∃ P : Fin 5 → ℤ × ℤ × ℤ, Cycle D P ∧ JN P} 3 :=
  ⟨⟨Nat.succ_pos 2, thirds, thirds_checked.1, thirds_checked.2.2.1⟩,
    fun D ⟨hd, _, hc, hj⟩ =>
      let ⟨w⟩ := frame_jn hc hj
      (limits D hd w).1⟩

/-- The reflected pentagon has a larger minimum, even without requiring inducedness. -/
theorem mirror_minimum :
    IsLeast {D : ℕ | 0 < D ∧ ∃ P : Fin 5 → ℤ × ℤ × ℤ, Cycle D P ∧ Mirror P} 33 :=
  ⟨⟨Nat.succ_pos 32, over33, over33_checked.1, over33_checked.2.2.2⟩,
    fun D ⟨hd, _, hc, hm⟩ =>
      let ⟨w, ha⟩ := frame_mirror hd hc hm
      (limits D hd w).2 ha⟩

end Grid358
