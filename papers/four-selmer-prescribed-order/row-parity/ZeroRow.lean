import ShaPrimary
import ImageProjection
import ShaTwo

open TauCeti TauCeti.ContCohomology FourSelmer.GroupType
noncomputable section
namespace FourSelmer.Tier

variable {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic] (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))
    (S : AddSubgroup (H1 (AbsoluteGaloisGroup K) W.PointCoeff))

theorem elementary_row [AddGroup.FG W.toAffine.Point]
    (ht : Nat.card {x : W.toAffine.Point | (2:ℕ) • x = 0} = 4)
    (hi : Nat.card ((rows W h₂ h₄ S).k '' {x | (2:ℕ) • x = 0}) = 4)
    {r j : ℕ}
    (hr : Nat.card (S.comap (forget W 2)) = 2^(r+2))
    (hj : Nat.card ((down W) '' (S.comap (forget W 4) : Set _)) = 4*2^j) :
    j = 0 ↔ Finite W.toAffine.Point ∧ elementary S ∧ Nat.card (primary S) = 2^r := by
  let D := rows W h₂ h₄ S
  have : Finite (S.comap (forget W 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hr]; positivity)
  rw [←projection_card W h₂ h₄ S] at hj
  have he : j = 0 ↔ Nat.card D.p.range = 4 := by
    change Nat.card D.p.range = 4*2^j at hj
    rw [hj]
    constructor
    · intro h; simp [h]
    · intro h
      exact (pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)).mp
        (show (2:ℕ)^j = 2^0 by omega)
  rw [he, D.zero_projection ht hi, elementary_image W h₂ h₄ S]
  refine ⟨fun ⟨hf,hm⟩ => ⟨hf,hm,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
  rw [primary_eq hm,←two_count W h₂ h₄ S]
  have hk := (kummer_min D.k D.ker2 ht hi).mpr hf
  have eq : D.a.ker = D.k.range := by ext x; exact D.ex2 x
  have hc := AddSubgroup.card_ker_mul_card_range D.a
  rw [eq,hk,hr,pow_add,mul_comm _ ((2:ℕ)^2)] at hc
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hc
#print axioms elementary_row
end FourSelmer.Tier
