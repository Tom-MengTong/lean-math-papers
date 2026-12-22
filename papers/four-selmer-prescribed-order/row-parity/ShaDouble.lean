import ShaPrimary
import RankFactor
open TauCeti TauCeti.ContCohomology FourSelmer.GroupType Module
noncomputable section
namespace FourSelmer.Tier

variable {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic] (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))
    (S : AddSubgroup (H1 (AbsoluteGaloisGroup K) W.PointCoeff))

def twoOfFour (H : Type) [AddCommGroup H] : Set H :=
  {x | ∃ y : H, (4:ℕ) • y = 0 ∧ (2:ℕ) • y = x}

theorem double_image :
    Set.range (fun x => (2:ℕ) • (rows W h₂ h₄ S).b x) =
      S.subtype '' twoOfFour S := by
  have he : (forget W 4).range = AddSubgroup.torsionBy _ (↑(4:ℕ)) :=
    W.range_explicitCoeff1_torsionCoeffIncl 4 h₄
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    let z : S := ⟨forget W 4 x.val,x.property⟩
    have hz : (4:ℕ) • z = 0 := by
      have hv : z.val ∈ (forget W 4).range := ⟨x.val,rfl⟩
      rw [he,AddSubgroup.torsionBy.nsmul_iff] at hv
      exact Subtype.ext hv
    exact ⟨2 • z,⟨z,hz,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have h : x.val ∈ (forget W 4).range := by
      rw [he,AddSubgroup.torsionBy.nsmul_iff]
      exact congrArg Subtype.val hx
    obtain ⟨g,hg⟩ := h
    refine ⟨⟨g,show forget W 4 g ∈ S by rw [hg]; exact x.property⟩,?_⟩
    change (2:ℕ) • forget W 4 g = (2:ℕ) • x.val
    rw [hg]

include h₂ h₄ in
theorem rank_product [AddGroup.FG W.toAffine.Point]
    (ht : Nat.card {x : W.toAffine.Point | (2:ℕ) • x = 0} = 4)
    {j : ℕ} (hj : Nat.card ((down W) '' (S.comap (forget W 4) : Set _)) = 4*2^j) :
    2^j = 2^(finrank ℤ W.toAffine.Point) * Nat.card (twoOfFour S) := by
  let D := rows W h₂ h₄ S
  rw [←projection_card W h₂ h₄ S,D.pi_count, double_image W h₂ h₄ S,
    image_rank D.k D.ker2 ht, Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ (show Function.Injective S.subtype from Subtype.val_injective),
    ← Nat.card_coe_set_eq,mul_assoc] at hj
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hj.symm

#print axioms rank_product
end FourSelmer.Tier
