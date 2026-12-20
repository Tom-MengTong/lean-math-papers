module

public import CasselsArithmetic.Kernel

@[expose] public section
/-! Translation by (0,0) in the generic function field. These identities
determine the normalization of the Vélu quotient over the ground field. -/
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

variable (a b : ℚ) [(model a b).IsElliptic]
local notation "W" => WeierstrassCurve.toAffine (model a b)
local notation "x" => genericX W
local notation "y" => genericY W
local notation "ι" => algebraMap ℚ (WeierstrassCurve.Affine.FunctionField W)

omit [(model a b).IsElliptic] in
theorem generic_nonzero : x ≠ 0 := by
  simpa using genericX_ne_algebraMap W 0

omit [(model a b).IsElliptic] in
theorem generic_source : y^2 = x^3 + ι a * x^2 + ι b * x := by
  have h := equation_genericX_genericY W
  rw [equation_iff] at h
  change y^2 + ι 0*x*y + ι 0*y = x^3 + ι a*x^2 + ι b*x + ι 0 at h
  simpa using h

theorem translation_x : translation W (marked a b) x = ι b / x := by
  rw [marked,translation_apply_genericX_some,map_zero,slope_of_X_ne (generic_nonzero a b)]
  have t := (translated _ _ _ _ (generic_nonzero a b) (generic_source a b)).1
  change ((y - 0)/(x - 0))^2 + ι 0*((y - 0)/(x - 0)) - ι a - x - 0 = _
  simpa using t

theorem translation_y : translation W (marked a b) y = -(ι b)*y/x^2 := by
  rw [marked,translation_apply_genericY_some,map_zero,slope_of_X_ne (generic_nonzero a b)]
  have tx := translation_x a b
  rw [marked,translation_apply_genericX_some,map_zero,slope_of_X_ne (generic_nonzero a b)] at tx
  rw [addY,negAddY,tx]
  change -((y - 0)/(x - 0) * (ι b / x - x) + y) - ι 0 * (ι b / x) - ι 0 = _
  simpa using (translated _ _ _ _ (generic_nonzero a b) (generic_source a b)).2

omit [(model a b).IsElliptic] in
theorem normalized_equation :
    ((quotientModel a b)⁄(WeierstrassCurve.Affine.FunctionField W)).toAffine.Equation
      (x + ι b / x) (y + -(ι b)*y/x^2) := by
  rw [equation_iff]
  let u := x + ι b / x
  let v := y + -(ι b)*y/x^2
  change v^2 + ι 0*u*v + ι 0*v = u^3 + ι a * u^2 + ι (-4*b)*u + ι (-4*a*b)
  simp only [map_mul,map_neg,map_ofNat,map_zero,zero_mul,add_zero]
  exact velu_equation _ _ _ _ (generic_nonzero a b) (generic_source a b)

end
end CasselsRelations.Arith
