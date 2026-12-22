import DivisibleSha
import SelmerParity
import Mathlib.Algebra.Module.ZMod

open TauCeti TauCeti.ContCohomology FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.Tier
variable {K : Type} [Field K] (W : WeierstrassCurve K) {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
  {κ : Type} {J : κ → Type} [∀ i, Field (J i)] [∀ i, Algebra K (J i)]
  (σ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (J i))

abbrev shaTwo := AddSubgroup.torsionBy (localSha W τ σ) (↑(2:ℕ))

def toSha : sel W τ σ 2 →+ shaTwo W τ σ where
  toFun x := ⟨⟨forget W 2 x, by
    exact (le_of_eq (sel_eq W τ σ 2)) x.property⟩, by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    apply Subtype.ext
    change (2:ℕ) • (forget W 2 x.val) = 0
    rw [← map_nsmul,nsmul_H1_eq_zero (fun t => AddSubgroup.torsionBy.nsmul t) x.val,map_zero]⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero (forget W 2)))
  map_add' x y := Subtype.ext (Subtype.ext (map_add (forget W 2) x.val y.val))

theorem onto [W.IsElliptic] (h₂ : IsUnit ((2:ℕ) : K)) :
    Function.Surjective (toSha W τ σ) := by
  intro y
  have h : y.val.val ∈ (forget W 2).range := by
    unfold forget
    rw [W.range_explicitCoeff1_torsionCoeffIncl 2 h₂,AddSubgroup.torsionBy.nsmul_iff]
    exact congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp y.property)
  obtain ⟨x,hx⟩ := h
  have hm : x ∈ sel W τ σ 2 := by
    rw [sel_eq W τ σ 2]
    change forget W 2 x ∈ localSha W τ σ
    rw [hx]
    exact y.val.property
  exact ⟨⟨x,hm⟩,Subtype.ext (Subtype.ext hx)⟩

abbrev shaModule : Module F (shaTwo W τ σ) :=
  AddCommGroup.zmodModule (n:=2) (fun x => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.property))

def shaLinear :
    letI := shaModule W τ σ
    letI := selModule W τ σ
    sel W τ σ 2 →ₗ[F] shaTwo W τ σ :=
  letI := shaModule W τ σ
  letI := selModule W τ σ
  AddMonoidHom.toZModLinearMap 2 (toSha W τ σ)

#print axioms onto
end FourSelmer.Tier
