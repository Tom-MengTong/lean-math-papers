module

public import CasselsArithmetic.Translation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

@[expose] public section
/-! Identification of the actual degree-two isogeny with the two
models, including the rational kernel. -/
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine TauCeti
noncomputable section
variable (a b : ℚ) [(model a b).IsElliptic]
local notation "W" => WeierstrassCurve.toAffine (model a b)
local notation "x" => genericX W
local notation "y" => genericY W
local notation "ι" => algebraMap ℚ (WeierstrassCurve.Affine.FunctionField W)
attribute [local instance] Fintype.ofFinite

theorem velu_x : veluX W (subgroup a b) = x + ι b / x := by
  let _ : Finite (pairSub (marked a b) (marked_twice a b)) := inferInstanceAs (Finite (subgroup a b))
  rw [veluX_def,map_sum,← Finset.sum_sub_distrib]
  refine (sum_pair (marked a b) (marked_twice a b) (marked_ne a b)
    (fun Q => translation W Q x - ι (Point.xCoord Q))).trans ?_
  have hz : Point.xCoord (marked a b) = 0 := by simp [marked]
  rw [translation_x,hz,translation_zero]
  simp

theorem velu_y : veluY W (subgroup a b) = y + -(ι b)*y/x^2 := by
  let _ : Finite (pairSub (marked a b) (marked_twice a b)) := inferInstanceAs (Finite (subgroup a b))
  rw [veluY_def,map_sum,← Finset.sum_sub_distrib]
  refine (sum_pair (marked a b) (marked_twice a b) (marked_ne a b)
    (fun Q => translation W Q y - ι (Point.yCoord Q))).trans ?_
  have hz : Point.yCoord (marked a b) = 0 := by simp [marked]
  rw [translation_y,hz,translation_zero]
  simp

theorem identify : quotientModel a b = veluCurve W (subgroup a b) := by
  apply eq_veluCurve_of_equation
  rw [velu_x,velu_y]
  exact normalized_equation a b

theorem shift_velu : shift a • (veluCurve W (subgroup a b)).toAffine =
    (partner a b).toAffine := by
  rw [← identify]
  exact shifted a b

def phi : Isogeny W (partner a b).toAffine :=
  (Isogeny.variableChangeIsogeny (shift a) (shift_velu a b)).comp
    (veluIsogeny W (subgroup a b))

theorem phi_degree : (phi a b).degree = 2 := by
  rw [phi,Isogeny.degree_comp,Isogeny.degree_variableChangeIsogeny,
    degree_veluIsogeny,card_subgroup,one_mul]

theorem phi_kernel : (phi a b).ker = subgroup a b := by
  have h := shift_velu a b
  have back : (shift a)⁻¹ • (partner a b).toAffine =
      (veluCurve W (subgroup a b)).toAffine := by rw [← h,inv_smul_smul]
  unfold phi
  apply le_antisymm
  · apply le_trans (Isogeny.ker_le_ker_comp (Isogeny.variableChangeIsogeny _ back) _)
    rw [← Isogeny.comp_assoc,Isogeny.variableChangeIsogeny_inv_comp,Isogeny.id_comp,
      ker_veluIsogeny]
  · exact le_trans (ker_veluIsogeny W (subgroup a b)).symm.le (Isogeny.ker_le_ker_comp _ _)

variable {r : Row} {D : ℕ}

theorem Good.smoothSource (h : Good r D) : (source r D).IsElliptic := h.elliptic.1

theorem Good.quotient (h : Good r D) :
    let _ : (source r D).IsElliptic := h.smoothSource
    ∃ φ : Isogeny (source r D).toAffine (target r D).toAffine,
      φ.degree = 2 ∧ φ.ker = @subgroup (coeffA r D) (coeffB r D) h.smoothSource := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.smoothSource
  rw [target_eq]
  exact ⟨phi (coeffA r D) (coeffB r D),phi_degree _ _,phi_kernel _ _⟩

end
end CasselsRelations.Arith
