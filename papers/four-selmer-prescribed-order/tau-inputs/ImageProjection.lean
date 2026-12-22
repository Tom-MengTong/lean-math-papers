import ActualRows

open TauCeti TauCeti.ContCohomology
noncomputable section
namespace FourSelmer.Tier

theorem projection_card {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic] (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))
    (L : AddSubgroup (H1 (AbsoluteGaloisGroup K) W.PointCoeff)) :
    Nat.card (rows W h₂ h₄ L).p.range =
    Nat.card ((down W) '' (L.comap (forget W 4) : Set _)) := by
  let D := rows W h₂ h₄ L
  let f := (L.comap (forget W 2)).subtype
  have hf : Function.Injective f := Subtype.val_injective
  have he : f '' (D.p.range : Set _) = down W '' (L.comap (forget W 4) : Set _) := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,⟨⟨y,hy⟩,rfl⟩,rfl⟩
  rw [← he,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ hf]
  rfl

variable {K : Type*} [Field K] (W : WeierstrassCurve K) {ι : Type*} {L : ι → Type*}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
  {κ : Type*} {J : κ → Type*} [∀ i, Field (J i)] [∀ i, Algebra K (J i)]
  (σ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (J i))

theorem from_ambient [DecidableEq K] [W.IsElliptic]
    (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))
    (tors : ∀ (k : W.toAffine.Point →+ (localSha W τ σ).comap (forget W 2)),
      (∀ x, k x = 0 ↔ ∃ y, (2:ℕ) • y = x) →
      Nat.card (k '' {t | (2:ℕ) • t = 0}) = 4)
    {r j : ℕ} (hr : Nat.card (sel W τ σ 2) = 2^(r+2))
    (hj : Nat.card ((down W) '' (sel W τ σ 4 : Set _)) = 4 * 2^j) :
    Nonempty ((sel W τ σ 4) ≃+ GroupType.shape (r+2-j) j) := by
  let D := rows W h₂ h₄ (localSha W τ σ)
  rw [sel_eq W τ σ 2] at hr
  rw [sel_eq W τ σ 4,← projection_card W h₂ h₄] at hj
  rw [sel_eq W τ σ 4]
  have he (x : (localSha W τ σ).comap (forget W 2)) : (2:ℕ) • x = 0 :=
    Subtype.ext (nsmul_H1_eq_zero (fun t => AddSubgroup.torsionBy.nsmul t) x.val)
  exact D.shape_from_counts he (tors D.k D.ker2) hr hj

#print axioms from_ambient
#print axioms projection_card
end FourSelmer.Tier
