import TwoConics

/-!
# Reflection on two norm planes

The transformation below is an explicit specialization of a reflection.
After completing a square, the two new norm values are supplied by the
two conics in the previous module.
-/

namespace RationalPentagons

variable {m p c D l : ℕ} {r v w : ℤ}

def normQ (t x y : ℚ) : ℚ := x^2 + t*y^2

def firstValue (t a z S R : ℚ) :=
  normQ t (-(a+t)*S) (R-2*z*S)

def secondValue (t a z S R : ℚ) :=
  normQ t (-z*(a-t)*S) (z*R-6*S)

theorem reflected_difference (t a z S R : ℚ) (he : a + z^2 = 3) :
    3*firstValue t a z S R - secondValue t a z S R =
      a * normQ t ((a-t)*S) R := by
  unfold firstValue secondValue normQ
  rw [show a = 3-z^2 by linarith]
  ring

/-- Completion of a square leaves a single diagonal coefficient. -/
theorem reflected_sum (t a z S R : ℚ) (he : a + z^2 = 3)
    {δ : ℚ} (hd : δ = 1+5*a) :
    t*δ*(firstValue t a z S R + 5*a*normQ t ((a-t)*S) R) =
      (t*(δ*R-2*z*S))^2 + t*(δ^2*(a-t)^2+64*a*t)*S^2 := by
  unfold firstValue normQ
  rw [hd, show a = 3-z^2 by linarith]
  ring

/-- Data sufficient for the two axial projections. -/
def NormPair (t p : ℚ) : Prop :=
  ∃ A C : ℚ, C+A ≠ 0 ∧ Value t C ∧ Value t (3*C-A) ∧
    Multiple t p A ∧ Multiple t p (C+5*A)

theorem value_normQ (t x y : ℚ) : Value t (normQ t x y) := by
  exact ⟨x,y,rfl⟩

/-- The diagonal coefficient after substituting S=w⁴ V/16. -/
theorem diagonal_scale {z p a t d E w H : ℚ}
    (hd : d*w^2 = 16*E) (ha : a*w^2 = p*z^2) (hh : (a-t)*w^2 = H) :
    t*(d^2*(a-t)^2+64*a*t)*(w^4/16)^2 =
      t*E^2*H^2 + p*(t/2)^2*z^2*w^6 := by
  rw [← hh, ← (show d*w^2/16 = E by linarith)]
  linear_combination (t^2*w^6/4)*ha

theorem conic_change {U V D t a δ w z : ℚ} (ht : 0 < t) (hd : 0 < δ)
    (hδ : δ = 1+5*a) (he : a + z^2 = 3) (hD : t*(δ^2*(a-t)^2+64*a*t)*(w^4/16)^2 = D) :
    ∃ S R : ℚ, t*δ*(firstValue t a z S R + 5*a*normQ t ((a-t)*S) R) =
      U^2 + D*V^2 := by
  let S := (w^4/16)*V
  let R := (U/t+2*z*S)/δ
  have h₁ : t*(δ*R - 2*z*S) = U := by
    dsimp [R]
    field_simp
    ring
  refine ⟨S,R,?_⟩
  rw [reflected_sum _ _ _ _ _ he hδ, h₁]
  dsimp [S]; linear_combination V^2*hD

/-- The diagonal target gives a value of p times the norm form. -/
theorem from_target {t p δ L E w l : ℚ} (ht : 0 < t) (hd : 0 < δ)
    (he : δ*w^2 = 16*E) (hl : Value t l)
    (h : t*δ*L = p*E*l) : Multiple t p L := by
  have hx : Value t t := ⟨0,1,by ring⟩
  refine ⟨l * (t * (w/(4*t))^2), hl.mul (hx.mul (value_square _ _)), ?_⟩
  apply mul_left_cancel₀ (show t*δ ≠ 0 by positivity)
  field_simp
  apply mul_left_cancel₀ hd.ne'
  linear_combination 16*h - p*l*he

theorem pair_from_conics {t p δ E w l V U a D z : ℚ}
    (ht : 0 < t) (hd : 0 < δ) (hp : 0 < p) (hE : 0 < E) (hl : 0 < l)
    (hδ : δ = 1+5*a) (he : a + z^2 = 3) (hw : δ*w^2 = 16*E)
    (ha : Multiple t p a) (ha' : 0 ≤ a)
    (hD : t*(δ^2*(a-t)^2+64*a*t)*(w^4/16)^2 = D)
    (h₁ : U^2 + D*V^2 = p*E*l) (h₂ : Value t l) :
    NormPair t p := by
  obtain ⟨S,R,hSR⟩ := conic_change (U := U) (V := V) ht hd hδ he hD
  let C := firstValue t a z S R
  let A := a * normQ t ((a-t)*S) R
  have h : t*δ*(C+5*A) = p*E*l := by
    dsimp [C,A]
    rw [← mul_assoc]
    exact hSR.trans h₁
  have hC : 0 ≤ C := by unfold C firstValue normQ; positivity
  have hA : 0 ≤ A := by unfold A normQ; positivity
  have hL : 0 < C+5*A := pos_of_mul_pos_right (show 0 < t*δ*(C+5*A) by rw [h]; positivity) (by positivity)
  refine ⟨A,C,by linarith,value_normQ _ _ _,?_,ha.mul (value_normQ _ _ _),
    from_target ht hd hw h₂ h⟩
  have hk : 3*C-A = secondValue t a z S R := by
    dsimp [C,A]
    linear_combination reflected_difference t a z S R he
  rw [hk]
  exact value_normQ _ _ _

theorem Ready.norm_pair (h : Ready m p r v w) (hm : Odd m) (hp : BasePrime m p) :
    NormPair (↑(2*m : ℕ) : ℚ) p := by
  obtain ⟨c,D,hc,hD,hpair⟩ := h.pair hp hm
  obtain ⟨l,hl,⟨U,V,h₁⟩,h₂⟩ := hpair.both hm
  let t := (↑(2*m : ℕ) : ℚ)
  let a := (p : ℚ)*(v/(w : ℚ))^2
  let z := (4 : ℚ)*r/w
  let E := (↑(factorE r w) : ℚ)
  let H := (↑(factorH m p v w) : ℚ)
  have hw : (w : ℚ) ≠ 0 := by exact_mod_cast h.w_ne
  have ht : 0 < t := by unfold t; have := hm.pos; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hE : 0 < E := by unfold E; exact_mod_cast h.e_pos
  have hav : a*w^2 = (p : ℚ)*v^2 := by dsimp [a]; field_simp
  have hz : a+z^2 = 3 := by
    have H₀ : 16*(r : ℚ)^2 + p*v^2 = 3*w^2 := by exact_mod_cast h.eqn
    unfold z a
    field_simp
    linarith
  have hw' : (1+5*a)*w^2 = 16*E := by
    have hF : 16*E = w^2 + 5*(p : ℚ)*v^2 := by unfold E; exact_mod_cast h.factor
    linear_combination 5*hav - hF
  have hh : (a-t)*w^2 = H := by
    unfold t H factorH
    push_cast
    linear_combination hav
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp.prime.pos
  refine pair_from_conics (D := D) (V := V) (U := U) ht (by positivity : 0 < 1+5*a) hp' hE
    (by exact_mod_cast hl.pos : 0 < (l : ℚ)) rfl hz hw' ?_ ha ?_ ?_ h₂
  · exact ⟨_,value_square _ (v/(w : ℚ)),rfl⟩
  · rw [diagonal_scale hw' hav hh]
    have hn := congrArg (Int.cast : ℤ → ℚ) hD
    unfold diagD at hn
    unfold t H E
    push_cast at hn ⊢
    rw [hn]; ring
  rw [h₁,Nat.cast_mul]
  have hn := congrArg (Int.cast : ℤ → ℚ) hc
  unfold diagC at hn
  push_cast at hn
  rw [hn]

theorem NormPair.deficits {t p : ℚ} (h : NormPair t p) :
    ∃ x y : ℚ, x+y = 1/2 ∧ Multiple t p (1-x^2) ∧ Multiple t p (1-y^2) := by
  obtain ⟨A,C,hne,hC,hB,hA,hL⟩ := h
  let y := (C-A)/(C+A)
  let x := 1/2-y
  refine ⟨x,y,by dsimp [x]; ring,?_,?_⟩
  · have hx : 1-x^2 = (C+5*A) * ((3*C-A) * (1/(2*(C+A)))^2) := by
      dsimp [x,y]
      field_simp
      ring
    rw [hx]
    exact hL.mul (hB.mul (value_square _ _))
  have hy : 1-y^2 = A * (C * (2/(C+A))^2) := by
    dsimp [y]
    field_simp
    ring
  rw [hy]
  exact hA.mul (hC.mul (value_square _ _))

/-- Rational transverse vectors for every twice-odd squared length.
The axial projections may be interchanged. -/
theorem ordered_projections (hm : Odd m) :
    ∃ x y : ℚ, x ≤ y ∧ x+y = 1/2 ∧ Projections (2*m) x y := by
  obtain ⟨p,hp⟩ := base_prime hm
  obtain ⟨r,v,w,h⟩ := hp.ready hm
  obtain ⟨x,y,hxy,hx,hy⟩ := (h.norm_pair hm hp).deficits
  rcases le_total x y with hle | hge
  · exact ⟨x,y,hle,hxy,hp.projections hm hx hy⟩
  exact ⟨y,x,hge,(add_comm _ _).trans hxy,hp.projections hm hy hx⟩

end RationalPentagons
