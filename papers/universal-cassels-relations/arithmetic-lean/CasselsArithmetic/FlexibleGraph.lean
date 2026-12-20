module

public import CasselsArithmetic.FlexibleEvery
public import CasselsArithmetic.AtlasThree

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Flexible
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

open QuotientAddGroup
open GlobalTag Atlas
variable {τ : Places}
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2

variable [(Xcurve r D).IsElliptic]

theorem unit_twice (u : ℚˣ) : value u + value u = 0 := by
  have e : value (u*u) = value (1:ℚˣ) :=
    (value_eq_square _ _).mpr (by rw [Units.val_mul,Units.val_one,mul_one];exact ⟨_,rfl⟩)
  simpa [value] using e

def labels (D : ℕ) (q : J → ℕ) (r : Row) [(Xcurve r D).IsElliptic] (τ : Places)
    (x : (Xcurve r D).selmerGroup (L := Loc) τ 2 × (J → F)) : Prop :=
  Primary x.1.val (scalar q 0 0 x.2) ∧ passes D q x.2 0 0

include s
theorem labels_add (x y : S × (J → F))
    (a : labels D q r τ x) (b : labels D q r τ y) :
    labels D q r τ (x+y) := by
  obtain ⟨⟨u,hu,eu⟩,au⟩ := a
  obtain ⟨⟨z,hz,ez⟩,az⟩ := b
  change Primary (x.1 + y.1).val (scalar q 0 0 (x.2+y.2)) ∧ passes D q (x.2+y.2) 0 0
  constructor
  · have t := s.sp
    have nz : scalar q 0 0 (x.2+y.2) ≠ 0 := mul_ne_zero
      (by unfold sign; simp) (Int.natCast_ne_zero.mpr (t.magnitude _).ne')
    let w : ℚˣ := Units.mk0 (scalar q 0 0 (x.2+y.2):ℚ) (by exact_mod_cast nz)
    refine ⟨w,rfl,?_⟩
    rw [AddSubgroup.coe_add,map_add,eu,ez]
    symm
    rw [show value u + value z = value (u*z) by simp [value],value_eq_square,
      Units.val_mul,hu,hz]
    have f := scalar_add q 0 0 x.2 y.2
    rw [add_zero] at f
    change IsSquare ((scalar q 0 0 (x.2+y.2):ℚ) * _)
    exact_mod_cast f
  apply (s.sp.target_passes _).mpr
  intro w
  rw [map_add,(s.sp.target_passes _).mp au w,(s.sp.target_passes _).mp az w,zero_add]

/-- Graph of the positive primary coordinate. We use the graph to
apply the bilinear identity without choosing additive sections. -/
def graph (s : Split D q l) (r : Row) [(Xcurve r D).IsElliptic] (τ : Places) :
    AddSubgroup ((Xcurve r D).selmerGroup (L := Loc) τ 2 × (J → F)) where
  carrier := {x | labels D q r τ x}
  zero_mem' := by
    change Primary (0:(Xcurve r D).selmerGroup (L := Loc) τ 2).val (scalar q 0 0 0) ∧ passes D q 0 0 0
    refine ⟨⟨1,by simp [scalar,mag,sign],by simp [value]⟩,
      (s.sp.target_passes _).mpr fun w => map_zero _⟩
  add_mem' := fun {x y} => labels_add s x y
  neg_mem' := by
    rintro x ⟨⟨u,hu,eu⟩,au⟩
    have n : -x.2 = x.2 := funext fun i => neg_eq_of_add_eq_zero_left (twice _)
    change Primary (-x.1).val (scalar q 0 0 (-x.2)) ∧ passes D q (-x.2) 0 0
    rw [n]
    exact ⟨⟨u,hu,by rw [AddSubgroup.coe_neg,map_neg,eu,neg_eq_of_add_eq_zero_left
      (unit_twice _)]⟩,au⟩

end Flexible
end
end CasselsRelations.Arith
