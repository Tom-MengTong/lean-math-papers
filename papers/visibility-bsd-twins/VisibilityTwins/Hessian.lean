module

public import VisibilityTwins.Chord

@[expose] public section

/-! Coordinates of the Hessian correspondence on the two 3-division loci.
All calculations apply to the twists over any characteristic-zero field. -/
namespace VisibilityTwins.Hessian
open WeierstrassCurve Affine

variable {K : Type*} [Field K]

def z (D x : K) := 3*x+25350*D
def X (D x : K) := 2511513225*D^2 / z D x
def Y (D x y : K) := 594441*D*y / z D x

def pE (D x : K) := psi (25350*D) (2471625*D^2) x
def pF (D x : K) := psi (-199290*D) (9930136905*D^2) x
def fE (D x y : K) := y^2-x*(x^2+25350*D*x+2471625*D^2)
def fF (D x y : K) := y^2-x*(x^2+(-199290*D)*x+9930136905*D^2)

variable {D x y u v r s : K}

lemma hessian_constants (D : K) :
    (25350*D)^2 - 3*(2471625*D^2) = 635207625*D^2 ∧
    -2*(25350*D)^3 + 9*(25350*D)*(2471625*D^2) = (-199290*D)*(12675*D)^2 ∧
    (635207625*D^2)^3 = 9930136905*D^2*(12675*D)^4 ∧
    (635207625*D^2)^2 = 2511513225*D^2*(12675*D)^2 ∧
    3*(635207625*D^2)^2 = 594441*D*(12675*D)^3 :=
  ⟨by ring,by ring,by ring,by ring,by ring⟩

lemma transformed_psi (h : z D x ≠ 0) :
    pF D (X D x)*z D x^4 = -2662405711705160433675*D^4*pE D x := by
  unfold pF pE psi X
  field_simp
  unfold z
  ring

lemma transformed_curve (h : z D x ≠ 0) :
    fF D (X D x) (Y D x y)*z D x^3 =
    353360102481*D^2*(z D x*fE D x y + pE D x) := by
  unfold fF fE pE psi X Y
  field_simp
  unfold z
  ring

lemma aligned_map (hx : z D x ≠ 0) (hu : z D u ≠ 0) (hr : z D r ≠ 0)
    (hc : Chord.aligned x y u v r s) :
    Chord.aligned (X D x) (Y D x y) (X D u) (Y D u v) (X D r) (Y D r s) := by
  unfold Chord.aligned at *
  unfold X Y
  field_simp
  unfold z
  linear_combination -3*2511513225*594441*D^3*(3*x+25350*D)*hc

variable [CharZero K]

lemma z_ne (hD : D ≠ 0) (hp : pE D x = 0) : z D x ≠ 0 := by
  intro h
  have eh : x = -8450*D := by unfold z at h; linear_combination h / 3
  rw [eh] at hp
  have kn : (-44832080762015625:K)*D^4 ≠ 0 := by norm_num; exact hD
  apply kn
  unfold pE psi at hp
  linear_combination hp

lemma X_ne (hD : D ≠ 0) (hx : z D x ≠ 0) (hu : z D u ≠ 0)
    (h : x ≠ u) : X D x ≠ X D u := by
  intro e
  rw [X,X,div_eq_div_iff hx hu] at e
  have ht := mul_left_cancel₀ (show (2511513225:K)*D^2 ≠ 0 by norm_num; exact hD) e
  apply h
  unfold z at ht
  linear_combination -ht / 3

lemma Y_inj (hD : D ≠ 0) (hx : z D x ≠ 0)
    (h : Y D x y = Y D x v) : y = v := by
  apply mul_left_cancel₀ (show (594441:K)*D ≠ 0 by norm_num; exact hD)
  exact (div_left_inj₀ hx).mp h

lemma psi_iff (hD : D ≠ 0) (h : z D x ≠ 0) :
    pF D (X D x) = 0 ↔ pE D x = 0 := by
  have he := transformed_psi h
  have hn : (-2662405711705160433675:K)*D^4 ≠ 0 := by norm_num; exact hD
  rw [← mul_eq_zero_iff_right (pow_ne_zero 4 h), he, mul_eq_zero_iff_left hn]

lemma nonsingular_iff (hD : D ≠ 0) (hp : pE D x = 0) :
    (Aux D).Nonsingular (X D x) (Y D x y) ↔ (E D).Nonsingular x y := by
  have h := z_ne hD hp
  have he := transformed_curve (y:=y) h
  have hn : (353360102481:K)*D^2 ≠ 0 := by norm_num; exact hD
  rw [← equation_iff_nonsingular_of_Δ_ne_zero (aux_smooth hD),
    ← equation_iff_nonsingular_of_Δ_ne_zero (E_smooth hD), Aux, E, equation, equation,
    ← sub_eq_zero, ← sub_eq_zero (a:=y^2)]
  change fF D (X D x) (Y D x y) = 0 ↔ fE D x y = 0
  rw [← mul_eq_zero_iff_right (pow_ne_zero 3 h),he,hp,add_zero,
      mul_eq_zero_iff_left hn, mul_eq_zero_iff_left h]

lemma preimage (hD : D ≠ 0) (hp : pF D u = 0) (v : K) :
    ∃ x y, pE D x = 0 ∧ X D x = u ∧ Y D x y = v := by
  have hu : u ≠ 0 := by
    intro h
    simp [pF,psi,h,hD] at hp
  let x := (2511513225*D^2/u - 25350*D)/3
  let y := v*z D x/(594441*D)
  have hz : z D x = 2511513225*D^2/u := by unfold z x; ring
  have hx : z D x ≠ 0 := by rw [hz]; exact div_ne_zero (by norm_num; exact hD) hu
  have ex : X D x = u := by rw [X,hz]; field_simp
  have ey : Y D x y = v := by unfold Y y; field_simp
  exact ⟨x,y,(psi_iff hD hx).mp (by rwa [ex]),ex,ey⟩

end VisibilityTwins.Hessian
