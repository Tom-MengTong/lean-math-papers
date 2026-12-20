module

public import CasselsArithmetic.TwistLabel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

/-- A basis comparison only. No equivariance on four-torsion is asserted. -/
def matchFour (h : Good r D) (k : Good r B) (hg : g^2 = 5) : (Xcurve r D).TorsionCoeff 4 ≃+ (Xcurve r B).TorsionCoeff 4 :=
  (markedBasis h hg).compare (markedBasis k hg)

theorem matchFirst :
    matchFour h k hg (rad_data h hg).lift4 = (rad_data k hg).lift4 :=
  Frame4.compare_x _ _

theorem matchSecond :
    matchFour h k hg (rad_data h (opposite_label hg)).lift4 =
      (rad_data k (opposite_label hg)).lift4 :=
  Frame4.compare_y _ _

theorem matchMarked :
    matchFour h k hg (marked4 (-2*coeffA r D) (coeffT r D)) =
      marked4 (-2*coeffA r B) (coeffT r B) := by
  rw [← sum_marked h hg,← sum_marked k hg,map_add,map_add,map_add,matchFirst,matchSecond]

theorem matchBoth {j : Closure} (hj : j^2 = 5) :
    matchFour h k hg (rad_data h hj).lift4 = (rad_data k hj).lift4 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans hg.symm) with rfl|rfl
  · exact matchFirst _ _ _
  · exact matchSecond _ _ _


def raw := restrictTwo (matchFour h k hg)

theorem label_raw {j : Closure} (hj : j^2 = 5) :
    raw h k hg (globalLabel h hj) = globalLabel k hj := by
  apply intoFour_inj
  rw [raw,restriction,label_four h hj,label_four k hj,map_add,matchBoth h k hg hj]

theorem twist_action (σ : AbsoluteGaloisGroup ℚ) (z : (Xcurve r D).TorsionCoeff 2) :
    raw h k hg (σ • z) = σ • raw h k hg z := by
  have e {j : Closure} (hj : j^2 = 5) :
      raw h k hg (σ • globalLabel h hj) = σ • raw h k hg (globalLabel h hj) := by
    rw [label_raw h k hg hj,label_move,label_move,label_raw h k hg (mapped_label hj σ)]
  rcases label_span h hg z with rfl|rfl|rfl|rfl
  · rw [smul_zero,map_zero,smul_zero]
  · exact e hg
  · exact e (opposite_label hg)
  · rw [smul_add,map_add,e hg,e (opposite_label hg),map_add,smul_add]

def matchTwo : (Xcurve r D).TorsionCoeff 2 →+[AbsoluteGaloisGroup ℚ] (Xcurve r B).TorsionCoeff 2 where
  toAddMonoidHom := raw h k hg
  map_smul' := twist_action h k hg

theorem matchTwo_bijective : Function.Bijective (matchTwo h k hg) :=
  restrict_bijective (matchFour h k hg)

theorem label_match {j : Closure} (hj : j^2 = 5) :
    matchTwo h k hg (globalLabel h hj) = globalLabel k hj := label_raw h k hg hj

theorem common_test (x : H1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)) :
    tests (markedTest r B) (explicitCoeff1 _ _ (matchTwo h k hg) continuous_of_discreteTopology x) =
      tests (markedTest r D) x := by
  refine carry_test _ _ _ _ _ (matchTwo_bijective h k hg).injective ?_ x
  apply intoFour_inj
  change intoFour _ (restrictTwo (matchFour h k hg) ((Xcurve r D).twoTorsionCoeff
    (originX r D) (originY r D))) = _
  rw [restriction,origin_into,origin_into,matchMarked]


end Twist
end
end CasselsRelations.Arith
