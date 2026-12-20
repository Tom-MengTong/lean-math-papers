module

public import CasselsArithmetic.Radicals
public import CasselsArithmetic.BasisFour

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open TauCeti

variable {a b : ℚ} [(model a b).IsElliptic]
variable {u v : Closure}

omit [(model a b).IsElliptic] in
theorem of_four {P : ((model a b)⁄Closure).toAffine.Point}
    (h : (P+P)+(P+P) = 0) :
    (model a b).pointCoeffEquiv P ∈ AddSubgroup.torsionBy (model a b).PointCoeff ((4:ℕ):ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff,← map_nsmul,show (4:ℕ) = 2*2 by rfl,mul_smul,two_smul,
    two_smul,h,map_zero]

def marked4 (a b : ℚ) [(model a b).IsElliptic] : (model a b).TorsionCoeff 4 :=
  ⟨(model a b).pointCoeffEquiv (.some 0 0 marked_smooth),of_four (P := .some 0 0 (marked_smooth (a := a) (b := b))) (by
    rw [Point.add_self_of_Y_eq (by simp [negY,model]),add_zero])⟩

def HalfData.lift4 (h : HalfData a b u v) : (model a b).TorsionCoeff 4 :=
  ⟨(model a b).pointCoeffEquiv h.liftPoint,of_four (P := h.liftPoint) (by rw [h.twice_lift,pointAt_twice])⟩

theorem marked4_ne : marked4 a b ≠ 0 := by
  intro e
  have eq := congrArg Subtype.val e
  change (model a b).pointCoeffEquiv (.some 0 0 marked_smooth) = 0 at eq
  exact Point.some_ne_zero _ ((model a b).pointCoeffEquiv.injective
    (eq.trans (map_zero _).symm))

theorem HalfData.lift4_ne (h : HalfData a b u v) : h.lift4 + h.lift4 ≠ 0 := by
  intro e
  have eq := congrArg Subtype.val e
  change (model a b).pointCoeffEquiv h.liftPoint + (model a b).pointCoeffEquiv h.liftPoint = 0 at eq
  rw [← map_add,h.twice_lift] at eq
  exact pointAt_ne _ ((model a b).pointCoeffEquiv.injective (eq.trans (map_zero _).symm))

theorem HalfData.lift4_neg (h : HalfData a b u v) : h.both.lift4 = -h.lift4 := by
  apply Subtype.ext
  exact (congrArg (model a b).pointCoeffEquiv h.neg_lift).trans (map_neg _ _)

theorem HalfData.lift4_flip (h : HalfData a b u v) :
    h.flip.lift4 = h.lift4 + marked4 a b := by
  apply Subtype.ext
  exact (congrArg (model a b).pointCoeffEquiv h.flip_lift).trans (map_add _ _ _)

omit [(model a b).IsElliptic] in
theorem killed_four (P : (model a b).TorsionCoeff 4) : (4:ℕ) • P = 0 := by
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul]
  exact AddSubgroup.torsionBy.nsmul_iff.mp P.property

abbrev Xcurve (r : Row) (D : ℕ) := model (-2*coeffA r D) (coeffT r D)
variable {r : Row} {D : ℕ} {g : Closure} [(Xcurve r D).IsElliptic]

theorem sum_marked (h : Good r D) (hg : g^2 = 5) :
    ((rad_data h hg).lift4 + (rad_data h hg).lift4) +
    ((rad_data h (opposite_label hg)).lift4 + (rad_data h (opposite_label hg)).lift4) =
    marked4 (-2*coeffA r D) (coeffT r D) := by
  apply Subtype.ext
  simp only [HalfData.lift4,marked4,AddSubgroup.coe_add,← map_add,
    HalfData.twice_lift,split_sum h hg]

def markedBasis (h : Good r D) (hg : g^2 = 5) : Frame4 ((Xcurve r D).TorsionCoeff 4) where
  x := (rad_data h hg).lift4
  y := (rad_data h (opposite_label hg)).lift4
  fx := killed_four _
  fy := killed_four _
  px := HalfData.lift4_ne _
  py := HalfData.lift4_ne _
  t := by rw [sum_marked h hg];exact marked4_ne
  card := (Xcurve r D).natCard_torsionCoeff (by norm_num : IsUnit ((4:ℕ) : ℚ))


end
end CasselsRelations.Arith
