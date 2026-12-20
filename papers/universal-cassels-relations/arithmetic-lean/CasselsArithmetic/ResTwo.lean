module

public import CasselsArithmetic.LocalIsogeny

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {R K : Type} [Field R] [Field K] [CharZero R] [CharZero K] [Algebra R K]
  {W V : WeierstrassCurve R} [W.IsElliptic] [V.IsElliptic]
  (τ : SeparableClosure R →ₐ[R] SeparableClosure K)

omit [CharZero R] [CharZero K] [W.IsElliptic] in
theorem base_zero (P : W.PointCoeff) : W.pointCoeffBaseChange τ P = 0 ↔ P = 0 := by
  obtain ⟨P,rfl⟩ := W.pointCoeffEquiv.surjective P
  cases P with
  | zero => rw [← Point.zero_def,map_zero,map_zero];simp
  | some x y h =>
    rw [pointCoeffBaseChange_pointCoeffEquiv_some,
      ← map_zero (W⁄K).pointCoeffEquiv, (W⁄K).pointCoeffEquiv.injective.eq_iff,
      ← map_zero W.pointCoeffEquiv, W.pointCoeffEquiv.injective.eq_iff]
    simp [Point.some_ne_zero]

omit [CharZero R] [CharZero K] in
theorem roots_inj : Function.Injective (kummerCoeffBaseChange 2 τ) := by
  intro x y h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply τ.injective
  have e := congrArg (fun z : KummerCoeff K 2 => (z.toMul : (SeparableClosure K)ˣ)) h
  rw [toMul_kummerCoeffBaseChange,toMul_kummerCoeffBaseChange] at e
  exact congrArg Units.val e

variable (φ : Isogeny W.toAffine V.toAffine)
  {η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup R] KummerCoeff R 2}
  {ξ : (ofIsogeny (φ.baseChange K)).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K 2}

omit [CharZero R] in
theorem two_change (i : Function.Bijective η) (j : Function.Bijective ξ)
    (x : (ofIsogeny φ).KerCoeff) :
    ξ (φ.kerCoeffBaseChange τ x) = kummerCoeffBaseChange 2 τ (η x) := by
  apply two_ext (natCard_kummerCoeff (two_unit K))
  rw [← map_zero ξ,j.injective.eq_iff,map_zero ξ,← map_zero (kummerCoeffBaseChange 2 τ),
    (roots_inj τ).eq_iff,← map_zero η,i.injective.eq_iff]
  rw [← Subtype.val_inj,Isogeny.coe_kerCoeffBaseChange,ZeroMemClass.coe_zero,
    base_zero]
  rw [← Subtype.val_inj (a := x) (b := 0), ZeroMemClass.coe_zero]

/-- The coefficient identifications over R and over K commute with restriction.
Only bijectivity is needed, and the choice of closure embedding is arbitrary. -/
theorem two_restrict (i : Function.Bijective η) (j : Function.Bijective ξ)
    (c : H1 (AbsoluteGaloisGroup R) (ofIsogeny φ).KerCoeff) (u : Rˣ)
    (e : explicitCoeff1 _ _ η continuous_of_discreteTopology c = value u) :
    explicitCoeff1 _ _ ξ continuous_of_discreteTopology (φ.kerRes τ c) =
      value (Units.map (algebraMap R K : R →* K) u) := by
  have k := explicitMap1_kummerMap 2 τ (two_unit R) u
  unfold value at *
  rw [← k, ← e, explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1,
    Isogeny.kerRes_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by ext1 x; exact two_change τ φ i j x) c

end
end CasselsRelations.Arith
