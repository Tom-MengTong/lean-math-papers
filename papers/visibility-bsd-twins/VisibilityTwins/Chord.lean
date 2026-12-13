module

public import VisibilityTwins.Tripling

@[expose] public section

/-! Addition by a secant on the two-torsion Weierstrass model. -/
namespace VisibilityTwins
open WeierstrassCurve Affine Affine.Point
namespace Chord

variable {k : Type*} [Field k] {a b x y u v r s : k}

/-- Collinearity of (x,y), (u,v) and (r,-s). -/
def aligned (x y u v r s : k) := (x-u)*(-s-y) = (r-x)*(y-v)

lemma divided {t c : k}
    (hx : (t*x+c)^2 = x*(x^2+a*x+b)) (hu : (t*u+c)^2 = u*(u^2+a*u+b))
    (h : x ≠ u) :
    x^2+x*u+u^2 + (a-t^2)*(x+u) + b - 2*t*c = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination hu - hx

lemma third (hx : (C a b).Equation x y) (hu : (C a b).Equation u v)
    (hr : (C a b).Equation r s) (h : x ≠ u) (h1 : r ≠ x) (h2 : r ≠ u)
    (hc : aligned x y u v r s) :
    r = ((y-v)/(x-u))^2-a-x-u := by
  let t := (y-v)/(x-u)
  let c := y-t*x
  have hd := sub_ne_zero.mpr h
  have ex : t*x+c = y := by dsimp [c]; ring
  have eu : t*u+c = v := by dsimp [c,t]; field_simp; ring
  have er : t*r+c = -s := by
    unfold aligned at hc
    dsimp [c,t]
    field_simp
    linear_combination -hc
  have h₁ := divided (a:=a) (b:=b) (x:=x) (u:=u) (t:=t) (c:=c)
    (by rw [ex]; exact (equation ..).mp hx)
    (by rw [eu]; exact (equation ..).mp hu) h
  have h₂ := divided (a:=a) (b:=b) (x:=r) (u:=u) (t:=t) (c:=c)
    (by rw [er, neg_sq]; exact (equation ..).mp hr)
    (by rw [eu]; exact (equation ..).mp hu) h2
  change r = t^2-a-x-u
  apply mul_left_cancel₀ (sub_ne_zero.mpr h1)
  linear_combination h₂ - h₁

variable [DecidableEq k]
variable {h₁ : (C a b).Nonsingular x y} {h₂ : (C a b).Nonsingular u v}
  {h₃ : (C a b).Nonsingular r s}

lemma aligned_of_add (h : x ≠ u)
    (he : some x y h₁ + some u v h₂ = some r s h₃) :
    aligned x y u v r s := by
  rw [add_of_X_ne h, some.injEq] at he
  unfold aligned
  rw [← he.1, ← he.2, addY, negY_eq, negAddY, slope_of_X_ne h]
  have hh := sub_ne_zero.mpr h
  field_simp
  ring

lemma add_of_aligned (h : x ≠ u) (h1 : r ≠ x) (h2 : r ≠ u)
    (hc : aligned x y u v r s) :
    some x y h₁ + some u v h₂ = some r s h₃ := by
  have he := third h₁.1 h₂.1 h₃.1 h h1 h2 hc
  have hX : (C a b).addX x u ((C a b).slope x u y v) = r := by
    rw [slope_of_X_ne h]
    simpa only [C,addX,zero_mul,add_zero] using he.symm
  rw [add_of_X_ne h, some.injEq]
  refine ⟨hX, ?_⟩
  rw [addY, negY_eq, negAddY, hX, slope_of_X_ne h]
  have hh := sub_ne_zero.mpr h
  unfold aligned at hc
  field_simp
  linear_combination hc

end Chord
end VisibilityTwins
