import ImageProjection
import IndexBounds
open TauCeti TauCeti.ContCohomology
namespace FourSelmer.Tier
variable {K : Type*} [Field K] (W : WeierstrassCurve K) {ι : Type*} {L : ι → Type*}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
  {κ : Type*} {J : κ → Type*} [∀ i, Field (J i)] [∀ i, Algebra K (J i)]
  (σ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (J i))

theorem some_type [DecidableEq K] [W.IsElliptic]
    (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))
    (tors : ∀ (k : W.toAffine.Point →+ (localSha W τ σ).comap (forget W 2)),
      (∀ x, k x = 0 ↔ ∃ y, (2:ℕ) • y = x) →
      Nat.card (k '' {t | (2:ℕ) • t = 0}) = 4)
    (hf : Finite (sel W τ σ 2)) :
    ∃ r j : ℕ, j ≤ r ∧ Nat.card (sel W τ σ 2) = 2^(r+2) ∧
    Nat.card ((down W) '' (sel W τ σ 4 : Set _)) = 4 * 2^j ∧
    Nonempty ((sel W τ σ 4) ≃+ GroupType.shape (r+2-j) j) := by
  let D := rows W h₂ h₄ (localSha W τ σ)
  rw [sel_eq W τ σ 2] at hf ⊢
  rw [sel_eq W τ σ 4,← projection_card W h₂ h₄]
  have he (x : (localSha W τ σ).comap (forget W 2)) : (2:ℕ) • x = 0 :=
    Subtype.ext (nsmul_H1_eq_zero (fun t => AddSubgroup.torsionBy.nsmul t) x.val)
  exact D.indices he (tors D.k D.ker2)
#print axioms some_type
end FourSelmer.Tier
