module

public import CasselsArithmetic.IsogenyRead
public import CasselsArithmetic.Explicit
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {a b : ℚ} [(model a b).IsElliptic]
  {V : WeierstrassCurve ℚ} [V.IsElliptic] (φ : Isogeny (model a b).toAffine V.toAffine)
  (K : Type) [Field K] [CharZero K] [DecidableEq K]

theorem killed_over (d : φ.degree = 2)
    (t : OnlyTwo (W := model a b) (torsionT a b)) :
    (ofIsogeny (φ.baseChange K)).pointMap (.some 0 0 marked_smooth) = 0 := by
  have e := Isogeny.Hom.pointMap_map (ofIsogeny φ) (algebraMap ℚ K) (torsionT a b)
  rw [kills_mark φ d t,Point.mapAlong_zero,Isogeny.Hom.ofIsogeny_map] at e
  have m : Point.mapAlong (algebraMap ℚ K) (algebraMap ℚ K).injective (torsionT a b) =
      (.some 0 0 marked_smooth : ((model a b)⁄K).toAffine.Point) := by
    rw [torsionT,Point.mapAlong_some]
    erw [Point.some.injEq,map_zero]
    exact ⟨rfl,rfl⟩
  rw [m] at e
  exact e

/-- The projected class is exactly the class for the isogeny *into*
the curve, expressed through the order-two coefficient isomorphism. -/
def Reads : Prop :=
  ∃ η : (ofIsogeny (φ.baseChange K).dual).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K 2,
    Function.Bijective η ∧ ∀ P : ((model a b)⁄K).toAffine.Point,
      explicitCoeff1 _ _ η continuous_of_discreteTopology ((φ.baseChange K).dual.kummerMap P)
        = project P

theorem base_read (d : φ.degree = 2) (t : OnlyTwo (W := model a b) (torsionT a b)) :
    Reads φ K := by
  have e : (φ.baseChange K).degree = 2 := (φ.degree_map (algebraMap ℚ K)).trans d
  obtain ⟨η,u,p⟩ := isogeny_read (W := (model a b)⁄K) (V := V⁄K)
    marked_smooth marked_y (φ.baseChange K) e (killed_over φ K d t)
  exact ⟨η,u,fun P => (p P).trans (project_value P).symm⟩

theorem Good.read_both {r : Row} {D : ℕ} (h : Good r D) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (model (coeffA r D) (coeffB r D)).toAffine (Xcurve r D).toAffine,
      ψ.degree = 2 ∧ ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L], Reads ψ L ∧
        Reads (a := -2*coeffA r D) (b := coeffT r D) ψ.dual L := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,deg,_⟩ := h.quotient
  change Isogeny (model (coeffA r D) (coeffB r D)).toAffine (Xcurve r D).toAffine at ψ
  refine ⟨ψ,deg,fun L _ _ _ => ⟨base_read ψ L deg h.only_two.1,?_⟩⟩
  exact base_read (a := -2*coeffA r D) (b := coeffT r D) ψ.dual L
    (ψ.degree_dual.trans deg) h.only_two.2

end
end CasselsRelations.Arith
