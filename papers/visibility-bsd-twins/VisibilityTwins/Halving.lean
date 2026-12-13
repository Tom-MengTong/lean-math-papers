module

public import VisibilityTwins.Rational

@[expose] public section

/-! Halving on C(a,b) via the two explicit quadratic equations. -/
namespace VisibilityTwins
open WeierstrassCurve Affine
open Affine.Point (some X_eq_iff add_self_of_Y_ne add_self_of_Y_eq add_of_X_ne)

namespace Halving

variable {k : Type*} [Field k] [CharZero k] {a b x y : k}

lemma rescale_classes (h : TwoClasses a b) : TwoClasses (4*a) (16*b) := by
  intro x y hx he
  have hx4 : x/4 ≠ 0 := div_ne_zero hx (by norm_num)
  have h4 : (C a b).Equation (x/4) (y/8) := by
    rw [equation] at he ⊢
    linear_combination he / 64
  rcases h _ _ hx4 h4 with h₁|h₂
  · left
    convert h₁.mul (IsSquare.sq 2) using 1
    ring
  · right
    convert h₂.mul (IsSquare.sq 2) using 1
    field_simp
    ring

/-- If x is square, one of the two lifts to C(-2a,a²-4b) has square x. -/
lemma lift_x (hc : a^2-4*b ≠ 0) (h' : TwoClasses (-2*a) (a^2-4*b))
    (he : (C a b).Equation x y) (hx : x ≠ 0) (hs : IsSquare x) :
    ∃ r : k, r ≠ 0 ∧ (r^2)^2 - (2*a+4*x)*r^2 + (a^2-4*b) = 0 := by
  obtain ⟨s,es⟩ := (isSquare_iff_exists_sq x).mp hs
  have hn : s ≠ 0 := fun h => hx (by rw [es,h]; simp)
  let t := a+2*x+2*y/s
  let t' := a+2*x-2*y/s
  have hprod : t*t' = a^2-4*b := by
    unfold t t'
    rw [equation,es] at he
    rw [es]
    field_simp
    linear_combination -4*he
  have hsum : t+t' = 2*a+4*x := by unfold t t'; ring
  have hne := mul_ne_zero_iff.mp (hprod ▸ hc : t*t' ≠ 0)
  have et : (C (-2*a) (a^2-4*b)).Equation t (2*s*t) := by
    rw [equation,← hprod]
    linear_combination -t^2*hsum - 4*t^2*es
  rcases h' _ _ hne.1 et with e|e
  · obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq t).mp e
    refine ⟨r,fun hh => hne.1 (by rw [hr,hh]; simp),?_⟩
    rw [← hr, ← hsum, ← hprod]
    ring
  · rw [← hprod,mul_div_cancel_left₀ _ hne.1] at e
    obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq t').mp e
    refine ⟨r,fun hh => hne.2 (by rw [hr,hh]; simp),?_⟩
    rw [← hr, ← hsum, ← hprod]
    ring

lemma half_coordinates (hb : b ≠ 0) (hc : a^2-4*b ≠ 0) (h' : TwoClasses (-2*a) (a^2-4*b))
    (he : (C a b).Equation x y) (hx : x ≠ 0) (hs : IsSquare x) :
    ∃ u v : k, v ≠ 0 ∧ (C a b).Equation u v ∧ ((u^2-b)/(2*v))^2 = x := by
  obtain ⟨r,hr,e⟩ := lift_x hc h' he hx hs
  obtain ⟨s,es⟩ := (isSquare_iff_exists_sq x).mp hs
  let u := (r^2-a+2*s*r)/2
  have eu : u^2+(a-r^2)*u+b = 0 := by
    unfold u
    linear_combination -e/4 - r^2*es
  have hu : u ≠ 0 := by
    intro h
    simp [h,hb] at eu
  refine ⟨u,r*u,mul_ne_zero hr hu,?_,?_⟩
  · rw [equation]
    linear_combination -u*eu
  · have e1 : (u^2-b)/(2*(r*u)) = s := by
      field_simp
      unfold u at *
      linear_combination -eu
    rw [e1,es]

variable [DecidableEq k]

lemma half (hb : b ≠ 0) (hc : a^2-4*b ≠ 0) (h' : TwoClasses (-2*a) (a^2-4*b))
    (h : (C a b).Nonsingular x y) (hx : x ≠ 0) (hs : IsSquare x) :
    ∃ Q : (C a b).Point, some x y h = Q+Q := by
  obtain ⟨u,v,hv,he,ex⟩ := half_coordinates hb hc h' h.1 hx hs
  have hd : (C a b).Δ ≠ 0 := by
    rw [disc]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) hc
  have hn := (equation_iff_nonsingular_of_Δ_ne_zero hd).mp he
  have hv' : v ≠ (C a b).negY u v := by
    rw [negY_eq]
    intro e
    apply hv
    linear_combination e/2
  have eX : (C a b).addX u u ((C a b).slope u u v v) = x := by
    rw [← ex,addX,slope_of_Y_ne rfl hv',negY_eq]
    simp only [C,zero_mul,add_zero,sub_zero,sub_neg_eq_add,← two_mul]
    field_simp
    linear_combination -4*(a+2*u)*(equation ..).mp he
  let Q := some u v hn
  have : some x y h = Q+Q ∨ some x y h = -(Q+Q) := by
    unfold Q
    rw [add_self_of_Y_ne hv']
    exact X_eq_iff.mp eX.symm
  rcases this with e|e
  · exact ⟨Q,e⟩
  · exact ⟨-Q,by rw [e, neg_add_rev]⟩

/-- Every double is a quadruple, with no finite-generation assumption. -/
theorem double_halves (hb : b ≠ 0) (hc : a^2-4*b ≠ 0)
    (h₀ : TwoClasses a b) (h₁ : TwoClasses (-2*a) (a^2-4*b))
    (P : (C a b).Point) : ∃ Q : (C a b).Point, P+P = (Q+Q)+(Q+Q) := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    by_cases hx : x = 0
    · have hy : y = 0 := by
        have he := (equation ..).mp h.1
        simpa [hx] using he
      exact ⟨0, add_self_of_Y_eq (by rw [negY_eq,hy,neg_zero])⟩
    rcases h₀ x y hx h.1 with hs|hs
    · obtain ⟨Q,e⟩ := half hb hc h₁ h hx hs
      exact ⟨Q,by rw [e]⟩
    · have ht : (C a b).Nonsingular 0 0 := by
        rw [nonsingular_iff',equation]
        exact ⟨by simp,Or.inl (by simpa [C] using hb)⟩
      have ex : (C a b).addX x 0 ((C a b).slope x 0 y 0) = b/x := by
        rw [addX,slope_of_X_ne hx]
        simp only [C,zero_mul,add_zero,sub_zero]
        field_simp
        linear_combination (equation ..).mp h.1
      have hp : ∃ Q : (C a b).Point, some x y h + some 0 0 ht = Q+Q := by
        rw [add_of_X_ne hx]
        exact half hb hc h₁ _ (ex ▸ div_ne_zero hb hx) (ex ▸ hs)
      obtain ⟨Q,he⟩ := hp
      refine ⟨Q,?_⟩
      rw [← he, add_add_add_comm, add_self_of_Y_eq (by rw [negY_eq,neg_zero] :
          (0:k) = (C a b).negY 0 0), add_zero]

end Halving
end VisibilityTwins
