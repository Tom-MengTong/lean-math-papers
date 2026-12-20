module

public import CasselsArithmetic.LocalFiber

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {K : Type} [Field K] [CharZero K] {W V : WeierstrassCurve ℚ}
  [W.IsElliptic] [V.IsElliptic] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

def atTwo (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    W.TorsionCoeff 2 ≃+ (W⁄K).TorsionCoeff 2 := by
  let _ : Finite (W.TorsionCoeff 2) := Nat.finite_of_card_ne_zero (by
    rw [W.natCard_torsionCoeff (two_unit ℚ)]; decide)
  let _ : Finite ((W⁄K).TorsionCoeff 2) := Nat.finite_of_card_ne_zero (by
    rw [(W⁄K).natCard_torsionCoeff (two_unit K)]; decide)
  refine AddEquiv.ofBijective (W.torsionCoeffBaseChange τ 2)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_,by
      rw [W.natCard_torsionCoeff (two_unit ℚ),(W⁄K).natCard_torsionCoeff (two_unit K)]⟩)
  intro x y e
  rw [← sub_eq_zero] at e ⊢
  rw [← map_sub] at e
  apply Subtype.ext
  apply (base_zero (W := W) τ _).mp
  rw [← W.coe_torsionCoeffBaseChange τ 2 (x-y),e,ZeroMemClass.coe_zero]

variable (f : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup ℚ] V.TorsionCoeff 2)
def atMap :
    (W⁄K).TorsionCoeff 2 →+[AbsoluteGaloisGroup K] (V⁄K).TorsionCoeff 2 where
  toAddMonoidHom := (atTwo τ V).toAddMonoidHom.comp (f.toAddMonoidHom.comp
    (atTwo τ W).symm.toAddMonoidHom)
  map_smul' σ z := by
    obtain ⟨x,rfl⟩ := (atTwo τ W).surjective z
    change atTwo τ V (f ((atTwo τ W).symm (σ • atTwo τ W x))) =
      σ • atTwo τ V (f ((atTwo τ W).symm (atTwo τ W x)))
    have e : σ • atTwo τ W x = atTwo τ W (absoluteGaloisGroupMap τ σ • x) :=
      (W.torsionCoeffBaseChange_smul τ 2 σ x).symm
    rw [e,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,map_smul]
    exact V.torsionCoeffBaseChange_smul τ 2 σ _

theorem atMap_base (x : W.TorsionCoeff 2) :
    atMap τ f (W.torsionCoeffBaseChange τ 2 x) = V.torsionCoeffBaseChange τ 2 (f x) :=
  congrArg (fun y => atTwo τ V (f y)) ((atTwo τ W).symm_apply_apply x)

theorem atMap_bij (j : Function.Bijective f) : Function.Bijective (atMap τ f) :=
  (atTwo τ V).bijective.comp (j.comp (atTwo τ W).symm.bijective)

theorem restrict_natural (x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 2)) :
    explicitCoeff1 _ _ (atMap τ f) continuous_of_discreteTopology (W.torsionRes τ 2 x) =
      V.torsionRes τ 2 (explicitCoeff1 _ _ f continuous_of_discreteTopology x) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1,
    W.torsionRes_eq_explicitMap1 τ 2,V.torsionRes_eq_explicitMap1 τ 2]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext;rfl) (by ext1 y; exact atMap_base τ f y) x
end
end CasselsRelations.Arith
