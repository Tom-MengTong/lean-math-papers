module

public import CasselsArithmetic.ResTwo

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {a b : ℚ} [(model a b).IsElliptic] {V : WeierstrassCurve ℚ} [V.IsElliptic]
  (φ : Isogeny V.toAffine (model a b).toAffine)
  (d : φ.degree = 2) (t : OnlyTwo (W := model a b) (torsionT a b))
  {η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
  (j : Function.Bijective η)
  {c : H1 (AbsoluteGaloisGroup ℚ) (ofIsogeny φ).KerCoeff} {u : ℚˣ}
  (e : explicitCoeff1 _ _ η continuous_of_discreteTopology c = value u)
  {K : Type} [Field K] [CharZero K] [DecidableEq K]
  (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

def read_here (f : Isogeny (V⁄K).toAffine ((model a b)⁄K).toAffine) : Prop :=
  ∃ ξ : (ofIsogeny f).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K 2,
    Function.Bijective ξ ∧ ∀ P : ((model a b)⁄K).toAffine.Point,
      explicitCoeff1 _ _ ξ continuous_of_discreteTopology (f.kummerMap P) = project P

include d t j e in
theorem local_selmer :
    φ.kerRes τ c ∈ (φ.baseChange K).kummerMap.range ↔ hit a b (algebraMap ℚ K (u:ℚ)) := by
  have h := base_read φ.dual K (φ.degree_dual.trans d) t
  change read_here (a := a) (b := b) (V := V) (K := K) (φ.dual.baseChange K).dual at h
  have m : (φ.dual.baseChange K).dual = φ.baseChange K := by
    change (φ.dual.map (algebraMap ℚ K)).dual = _
    rw [Isogeny.dual_map,Isogeny.dual_dual]
  rw [m] at h
  obtain ⟨ξ,k,l⟩ := h
  have r := two_restrict τ φ j k c u e
  constructor
  · rintro ⟨P,f⟩
    rw [← f] at r
    exact ⟨Units.map (algebraMap ℚ K : ℚ →* K) u, rfl, P, (l P).symm.trans r⟩
  · rintro ⟨v,w,P,p⟩
    have a : v = Units.map (algebraMap ℚ K : ℚ →* K) u := Units.ext w
    rw [a] at p
    exact ⟨P, (explicitCoeff1_bijective _ _ k).injective ((l P).trans (p.trans r.symm))⟩

end
end CasselsRelations.Arith
