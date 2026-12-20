module

public import CasselsArithmetic.Points
public import CasselsArithmetic.Classes
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.TwoDescent

@[expose] public section
/-! Kummer projection by the marked rational 2-torsion point.
The character used here is identified with the Weil pairing by
WeierstrassCurve.twoTorsionCharacter_eq_weilPairing. -/
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.ContCohomology
noncomputable section
variable {K : Type} [Field K] [CharZero K] [DecidableEq K] {a b : ℚ} [(model a b).IsElliptic]

def project (P : ((model a b)⁄K).toAffine.Point) : ScalarH K :=
  explicitCoeff1 (AbsoluteGaloisGroup K) (((model a b)⁄K).TorsionCoeff 2)
    (((model a b)⁄K).twoTorsionCharacter marked_smooth marked_y (two_unit K))
    continuous_of_discreteTopology (((model a b)⁄K).kummerMap 2 (two_unit K) P)

theorem project_value (P : ((model a b)⁄K).toAffine.Point) :
    project P = value (((model a b)⁄K).twoDescentUnit marked_smooth marked_y P) :=
  explicitCoeff1_twoTorsionCharacter_kummerMap _ _ _ P

theorem project_x {x y : K} (P : ((model a b)⁄K).toAffine.Nonsingular x y)
    (ne : x ≠ 0) {z k : K} (eq : x = z*k^2) :
    ∃ v : Kˣ, (v:K) = z ∧ project (.some x y P) = value v := by
  rw [project_value]
  apply value_factor (k := k)
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _ ne,sub_zero,eq]

theorem project_zero {k : K} (eq : (b:K) = 5*k^2) :
    ∃ v : Kˣ, (v:K) = 5 ∧
      project (.some 0 0 (marked_smooth (K := K) (a := a) (b := b))) = value v := by
  rw [project_value]
  apply value_factor (k := k)
  rw [coe_twoDescentUnit_some_of_eq _ _ _ _ rfl,evalEval_polynomialX_zero,neg_neg]
  exact eq

variable {r : Row} {D : ℕ}
theorem Good.marked_projection (h : Good r D) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    ∃ v : ℚˣ, (v:ℚ) = 5 ∧ value v ≠ 0 ∧
      project (.some 0 0 (marked_smooth (K := ℚ) (a := coeffA r D) (b := coeffB r D))) = value v ∧
      project (.some 0 0 (marked_smooth (K := ℚ) (a := -2*coeffA r D) (b := coeffT r D))) =
        value v := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  obtain ⟨v,ev,hs⟩ := project_zero (a := coeffA r D) (b := coeffB r D)
    (k := (r.W:ℚ)^2*D) (by simp only [coeffB,Rat.cast_id];ring)
  obtain ⟨u,eu,ht⟩ := project_zero (a := -2*coeffA r D) (b := coeffT r D)
    (k := 4*(r.N.natAbs:ℚ)*D) (by simp only [coeffT,Rat.cast_id];ring)
  have he : u = v := Units.ext (eu.trans ev.symm)
  exact ⟨v,ev,value_five_ne ev,hs,ht.trans (congrArg value he)⟩

theorem Good.split_projection (h : Good r D) {g : K} (hg : g^2 = 5) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    (∃ v : Kˣ, (v:K) = -(D : K)*(10+2*g) ∧
      project (pointAt (source_root r D g hg)) = value v) ∧
    (∃ v : Kˣ, (v:K) = (D : K)*(10+2*g) ∧
      project (pointAt (target_root r D g hg)) = value v) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  exact ⟨project_x _ (h.roots_ne hg).1 (source_factor r D g hg),
         project_x _ (h.roots_ne hg).2 (target_factor r D g hg)⟩

end
end CasselsRelations.Arith
