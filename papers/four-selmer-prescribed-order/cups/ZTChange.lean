import ZTGrid
import CasselsArithmetic.ResTwo

/-! A pair of rational two-torsion axes remains a basis at every
completion. The two scalar tests commute with restriction of cocycles. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Patch
open Plane
variable {X : WeierstrassCurve ℚ} [X.IsElliptic]
    {K : Type} [Field K] [CharZero K] (j : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (D : Flat X)
local notation "V" => X.TorsionCoeff 2

def flatten (B : Split.Basis X) : Flat X :=
  ⟨B.p,B.q,B.hp,B.hq,B.neq,B.fixed⟩

include j D in
theorem Flat.res_fixed (s : AbsoluteGaloisGroup K) (x : (X⁄K).TorsionCoeff 2) :
    s • x = x := by
  obtain ⟨z,rfl⟩ := (atTwo j X).surjective x
  change s • X.torsionCoeffBaseChange j 2 z = X.torsionCoeffBaseChange j 2 z
  exact (X.torsionCoeffBaseChange_smul j 2 s z).symm.trans
    (congrArg (X.torsionCoeffBaseChange j 2) (D.fixed _ _))

def base (D : Flat X) : Flat (X⁄K) where
  a := atTwo j X D.a
  b := atTwo j X D.b
  pa := (map_ne_zero_iff _ (atTwo j X).injective).mpr D.pa
  pb := (map_ne_zero_iff _ (atTwo j X).injective).mpr D.pb
  ne := (atTwo j X).injective.ne D.ne
  fixed := D.res_fixed j

theorem coordinates_commute {v : V} (n : v ≠ 0) (x : V) :
    (base j D).project (atTwo j X v) (X.torsionCoeffBaseChange j 2 x) =
      kummerCoeffBaseChange 2 j (D.project v x) := by
  have nn := (map_ne_zero_iff _ (atTwo j X).injective).mpr n
  apply two_ext (natCard_kummerCoeff (two_unit K))
  change (base j D).project (atTwo j X v) (atTwo j X x) = 0 ↔ _
  rw [Flat.kernel _ _ nn, map_eq_zero_iff _ (roots_inj j),Flat.kernel _ _ n,
    map_eq_zero_iff _ (atTwo j X).injective,(atTwo j X).injective.eq_iff]

theorem class_commutes {v : V} (n : v ≠ 0) (z : Coh X 2) (u : ℚˣ)
    (e : D.extract v z = value u) :
    (base j D).extract (atTwo j X v) (X.torsionRes j 2 z) =
      value (Units.map (algebraMap ℚ K : ℚ →* K) u) := by
  have k := explicitMap1_kummerMap 2 j (two_unit ℚ) u
  unfold Flat.extract tests value at *
  rw [← k, ← e,explicitCoeff1_eq_explicitMap1,explicitCoeff1_eq_explicitMap1,
    X.torsionRes_eq_explicitMap1 j 2]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext;rfl) (by ext1 x; exact coordinates_commute j D n x) z

#print axioms class_commutes
end FourSelmer.Patch
