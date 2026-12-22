import RadicalDegree
import ActualRows

open TauCeti TauCeti.ContCohomology FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.Tier

variable {K : Type} [Field K] (W : WeierstrassCurve K) {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
  {κ : Type} {J : κ → Type} [∀ i, Field (J i)] [∀ i, Algebra K (J i)]
  (σ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (J i))

theorem exponent_four (x : sel W τ σ 4) : (4:ℕ) • x = 0 := by
  apply Subtype.ext
  exact nsmul_H1_eq_zero (fun t => AddSubgroup.torsionBy.nsmul t) x.val

abbrev selModule : Module F (sel W τ σ 2) :=
  AddCommGroup.zmodModule (n:=2) (exponent W τ σ)

/-- The missing arithmetic comparison, stated on *full* two-Selmer,
before quotienting out the two-dimensional torsion contribution. -/
def RadicalInput : Prop :=
  letI := selModule W τ σ
  ∃ V : forms F (sel W τ σ 2),
    (sel W τ σ 2).subtype '' (LinearMap.ker V.val : Set _) =
      down W '' (sel W τ σ 4 : Set _)

theorem parity_of_radical (h : RadicalInput W τ σ) {r j : ℕ}
    (hr : Nat.card (sel W τ σ 2) = 2^(r+2))
    (hj : Nat.card (down W '' (sel W τ σ 4 : Set _)) = 4 * 2^j) :
    j % 2 = r % 2 := by
  let _ := selModule W τ σ
  obtain ⟨V,hV⟩ := h
  apply GroupType.parity_radical V hr
  rw [← hV, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ (show Function.Injective
    (sel W τ σ 2).subtype from Subtype.val_injective)] at hj
  exact hj

#print axioms parity_of_radical
end FourSelmer.Tier
