module

public import CasselsArithmetic.InertiaSeparation

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ValuativeRel Filter
open scoped Topology
abbrev PadicSnap (p : ℕ) [Fact p.Prime] :=
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p]

/-- Test one conjugate at a time. Both denominators are in the global field. -/
theorem fixes_cleared {p : ℕ} [Fact p.Prime] (τ : PadicSnap p)
    {g : AbsoluteGaloisGroup ℚ_[p]} (hg : g ∈ inert ℚ_[p]) (x : SeparableClosure ℚ)
    (hx : Cleared p x) (hu : Cleared p ((absoluteGaloisGroupMap τ g x - x)⁻¹)) :
    absoluteGaloisGroupMap τ g x = x := by
  obtain ⟨σ,hσ,rfl⟩ := hg
  change Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]) at σ
  let i : SeparableClosure ℚ →ₐ[ℤ] AlgebraicClosure ℚ_[p] :=
    ((separableClosure ℚ_[p] (AlgebraicClosure ℚ_[p])).val.restrictScalars ℤ).comp
      (τ.restrictScalars ℤ)
  let j := AlgHom.id ℤ (AlgebraicClosure ℚ_[p])
  have k : i (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ) x)
      = σ (i x) := by
    change (↑(τ _) : AlgebraicClosure ℚ_[p]) = σ ↑(τ x)
    exact (congrArg Subtype.val (absoluteGaloisGroupMap_commutes τ
      (absoluteGaloisGroupRestrictEquiv ℚ_[p] σ) x)).trans
      (coe_absoluteGaloisGroupRestrictEquiv_apply _ σ _)
  apply i.injective
  refine k.trans (inertia_separates hσ (i x) (hx.localize i j rfl) (hu.localize i j ?_))
  exact ((map_inv₀ i _).trans (congrArg Inv.inv ((map_sub i _ _).trans
    (congrArg (· - i x) k)))).symm

/-- The local inertia groups eventually lie in any given identity
neighbourhood of the global group, uniformly in the embeddings. -/
theorem cofinite_inertia {U : Set (AbsoluteGaloisGroup ℚ)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ τ : PadicSnap p.val, ∀ g ∈ inert ℚ_[p.val], absoluteGaloisGroupMap τ g ∈ U := by
  obtain ⟨E,_,hE⟩ := (krullTopology_mem_nhds_one_iff ℚ (SeparableClosure ℚ) U).mp hU
  let b := Module.finBasis ℚ E
  have good : ∀ᶠ p : Nat.Primes in cofinite, ∀ i, Cleared p.val (E.val (b i)) ∧
      ∀ f : E →ₐ[ℚ] SeparableClosure ℚ, Cleared p.val ((f (b i) - E.val (b i))⁻¹) :=
    eventually_all.mpr fun i => (eventually_cleared _).and
      (eventually_all.mpr fun _ => eventually_cleared _)
  filter_upwards [good] with p hp
  let : Fact p.val.Prime := ⟨p.property⟩
  intro τ g hg
  apply hE
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  let f := (absoluteGaloisGroupMap τ g).toAlgHom.comp E.val
  have e : f.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => fixes_cleared τ hg _ (hp i).1 ((hp i).2 f)
  exact fun x hx => LinearMap.congr_fun e ⟨x,hx⟩

end
end CasselsRelations.Arith
