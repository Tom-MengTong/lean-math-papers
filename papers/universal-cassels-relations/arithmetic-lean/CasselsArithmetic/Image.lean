module

public import CasselsArithmetic.Valuation
public import CasselsArithmetic.Comparison

@[expose] public section
/-! Exhaustion of the scalar Kummer image for a split twist model
using the actual point set. The product of the two nonzero roots
is a square of norm |p|². -/
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖

theorem value_zero_iff (z : Rˣ) : value z = 0 ↔ IsSquare (z:R) := by
  simpa [show value (1:Rˣ) = 0 by simp [value]] using value_eq_square z 1

variable {a b : ℚ} [(model a b).IsElliptic]

omit [(model a b).IsElliptic] in
theorem cubic_point {x y : R} (H : ((model a b)⁄R).toAffine.Nonsingular x y)
    {u v : R} (sm : u+v = -(a:R)) (pr : u*v = (b:R)) :
    IsSquare (x*(x-u)*(x-v)) := by
  have eq := H.1
  rw [equation_iff] at eq
  change y^2 + algebraMap ℚ R 0*x*y + algebraMap ℚ R 0*y =
    x^3 + (a:R)*x^2 + (b:R)*x + algebraMap ℚ R 0 at eq
  rw [map_zero] at eq
  refine ⟨y,?_⟩
  linear_combination -eq - x^2 * sm + x * pr

theorem project_identity : project (a := a) (b := b) (0 : ((model a b)⁄R).toAffine.Point) = 0 := by
  simp [project]

theorem project_root {u : R} (hu : u^2 + (a:R)*u + (b:R) = 0) (ne : u ≠ 0) :
    ∃ v : Rˣ, (v:R) = u ∧ project (pointAt hu) = value v :=
  project_x _ ne (k := 1) (by simp)

theorem image_line (odd : 2 < p) {u : R} (hu : u^2 + (a:R)*u + (b:R) = 0)
    (ha : ‖(a:R)‖ ≤ δ) (hb : ‖(b:R)‖ = δ^2) (sq : IsSquare (b:R)) :
    ‖u‖ = δ ∧ project (pointAt hu) ≠ 0 ∧
    ∀ z : ScalarH R, (∃ P : ((model a b)⁄R).toAffine.Point, project P = z) ↔
      z = 0 ∨ z = project (pointAt hu) := by
  let v : R := -(a:R) - u
  have sm : u+v = -(a:R) := by unfold v;ring
  have pr : u*v = (b:R) := by unfold v;linear_combination -hu
  have n := root_norms (u := u) (v := v) (by rw [sm,norm_neg]; exact ha) (pr ▸ hb)
  have ne : u ≠ 0 := norm_pos_iff.mp (by rw [n.1]; exact uniformizer_pos)
  obtain ⟨t,et,pt⟩ := project_root hu ne
  refine ⟨n.1,?_,fun z => ⟨?_,?_⟩⟩
  · rw [pt,ne_eq,value_zero_iff,et]
    exact no_square_norm n.1
  · rintro ⟨P,rfl⟩
    cases P with
    | zero => exact Or.inl project_identity
    | some x y H =>
      rw [project_value]
      by_cases h : x = 0
      · left
        rw [value_zero_iff,coe_twoDescentUnit_some_of_eq _ _ _ _ h,evalEval_polynomialX_zero,neg_neg]
        exact sq
      · rw [pt,value_zero_iff,value_eq_square,coe_twoDescentUnit_some_of_ne _ _ _ _ h,sub_zero,et]
        exact cubic_classes odd h n.1 n.2 (pr.symm ▸ sq) (cubic_point H sm pr)
  · rintro (rfl|rfl)
    · exact ⟨0,project_identity⟩
    · exact ⟨pointAt hu,rfl⟩

end
end CasselsRelations.Arith
