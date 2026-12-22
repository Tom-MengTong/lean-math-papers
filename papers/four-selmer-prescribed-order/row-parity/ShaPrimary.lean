import PrimaryTwo
import ImageProjection
import ShaTwo

open TauCeti TauCeti.ContCohomology FourSelmer.GroupType
noncomputable section
namespace FourSelmer.Tier

variable {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic] (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))
    (S : AddSubgroup (H1 (AbsoluteGaloisGroup K) W.PointCoeff))

theorem elementary_image :
    (∀ x, (2:ℕ) • (rows W h₂ h₄ S).b x = 0) ↔ elementary S := by
  rw [elementary_iff]
  have he : (forget W 4).range = AddSubgroup.torsionBy _ (↑(4:ℕ)) :=
    W.range_explicitCoeff1_torsionCoeffIncl 4 h₄
  constructor
  · intro h y hy
    have hv : y.val ∈ (forget W 4).range := by
      rw [he,AddSubgroup.torsionBy.nsmul_iff]
      exact congrArg Subtype.val hy
    obtain ⟨g,hg⟩ := hv
    have hu : g ∈ S.comap (forget W 4) := by
      rw [AddSubgroup.mem_comap,hg]
      exact y.property
    apply Subtype.ext
    change (2:ℕ) • y.val = 0
    rw [← hg]
    exact h ⟨g,hu⟩
  · intro h x
    let y : S := ⟨forget W 4 x.val,x.property⟩
    have hy : (4:ℕ) • y = 0 := by
      have hv : y.val ∈ (forget W 4).range := ⟨x.val,rfl⟩
      rw [he,AddSubgroup.torsionBy.nsmul_iff] at hv
      exact Subtype.ext hv
    exact congrArg Subtype.val (h y hy)

theorem two_count :
    Nat.card (rows W h₂ h₄ S).a.range =
      Nat.card (AddSubgroup.torsionBy S (↑(2:ℕ))) := by
  let D := rows W h₂ h₄ S
  have he : (forget W 2).range = AddSubgroup.torsionBy _ (↑(2:ℕ)) :=
    W.range_explicitCoeff1_torsionCoeffIncl 2 h₂
  have hv : (D.a.range : Set _) = S.subtype '' (AddSubgroup.torsionBy S (↑(2:ℕ)) : Set _) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨⟨_,x.property⟩,?_,rfl⟩
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      apply Subtype.ext
      have h : forget W 2 x.val ∈ (forget W 2).range := ⟨x.val,rfl⟩
      rw [he,AddSubgroup.torsionBy.nsmul_iff] at h
      exact h
    · rintro ⟨x,hx,rfl⟩
      have hx := AddSubgroup.torsionBy.nsmul_iff.mp hx
      have h : x.val ∈ (forget W 2).range := by
        rw [he,AddSubgroup.torsionBy.nsmul_iff]
        exact congrArg Subtype.val hx
      obtain ⟨g,hg⟩ := h
      exact ⟨⟨g,show forget W 2 g ∈ S by rw [hg]; exact x.property⟩,hg⟩
  change Nat.card (D.a.range : Set (H1 (AbsoluteGaloisGroup K) W.PointCoeff)) = _
  rw [hv,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ (show Function.Injective
    S.subtype from Subtype.val_injective)]
  rfl
#print axioms elementary_image
#print axioms two_count
end FourSelmer.Tier
