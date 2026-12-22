import MarkedSha
import ShaTwo
import ExistentialType
import GroupEvent

/-! Matrices of a specified quotient pairing on the actual cohomological
Selmer groups. The mark only concerns Sel₂ and the map to Sha. -/
open FourSelmer.Chart FourSelmer.Flip FourSelmer.Character
noncomputable section
namespace FourSelmer.Tier
variable {K : Type} [Field K] (W : WeierstrassCurve K) {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
  {κ : Type} {J : κ → Type} [∀ i, Field (J i)] [∀ i, Algebra K (J i)]
  (σ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (J i))

abbrev shaMap := (shaTwo W τ σ).subtype.comp (toSha W τ σ)
abbrev marking (a b : ℕ) := Mark _ _ (shaMap W τ σ) a b

def sampleRow [DecidableEq K] [W.IsElliptic] : Sample.Row where
  S₂ := sel W τ σ 2
  S₄ := sel W τ σ 4
  Sha := localSha W τ σ
  exponent := exponent_four W τ σ
  rank := Module.finrank ℤ W.toAffine.Point

variable {Q : Type} [AddCommGroup Q] [W.IsElliptic]
  (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))
  {a b : ℕ} (m : marking W τ σ a b) (D : PerfectQuotient (localSha W τ σ) Q)
include h₂ h₄ in
theorem marked_image :
    Nat.card (down W '' (sel W τ σ 4 : Set _)) =
      4 * Nat.card (radical (m.form D)) := by
  let X := {s : sel W τ σ 2 // ∃ y, (2:ℕ) • y = shaMap W τ σ s}
  have hsurj (y : localSha W τ σ) (hy : (2:ℕ) • y = 0) :
      ∃ x, shaMap W τ σ x = y := by
    obtain ⟨x,hx⟩ := onto W τ σ h₂ ⟨y,AddSubgroup.torsionBy.nsmul_iff.mpr hy⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  have hf (s : X) : s.val.val ∈ down W '' (sel W τ σ 4 : Set _) := by
    obtain ⟨y,hy⟩ := s.property
    exact (lift_iff W τ σ h₂ h₄ _).mpr
      ⟨s.val.property,y.val,y.property,congrArg Subtype.val hy⟩
  let f : X → ↥(down W '' (sel W τ σ 4 : Set _)) := fun s => ⟨_,hf s⟩
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      have hv := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hv)
    · rintro ⟨x,hx⟩
      obtain ⟨h,y,hy,he⟩ := (lift_iff W τ σ h₂ h₄ x).mp hx
      exact ⟨⟨⟨x,h⟩,⟨y,hy⟩,Subtype.ext he⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hb)).symm.trans (m.lifts_size D hsurj)

include h₂ h₄ in
theorem marked_row [DecidableEq K]
    (tors : ∀ (k : W.toAffine.Point →+ (localSha W τ σ).comap (forget W 2)),
      (∀ x, k x = 0 ↔ ∃ y, (2:ℕ) • y = x) →
      Nat.card (k '' {t | (2:ℕ) • t = 0}) = 4) :
    (sampleRow W τ σ).r = a+b ∧
      2^(sampleRow W τ σ).j = Nat.card (radical (m.form D)) := by
  have hfin : Finite (sel W τ σ 2) :=
    Nat.finite_of_card_ne_zero (by rw [m.two_size]; positivity)
  obtain ⟨r,j,_,_,hj,hg⟩ := some_type W τ σ h₂ h₄ tors hfin
  constructor
  · change Nat.log 2 (Nat.card (sel W τ σ 2)) - 2 = _
    rw [m.two_size, Nat.log_pow (by decide : 1 < 2)]
    omega
  · change 2^(GroupType.doubleDim (exponent_four W τ σ)) = _
    rw [GroupType.double_index _ hg]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (hj.symm.trans (marked_image W τ σ h₂ h₄ m D))

#print axioms marked_image
#print axioms marked_row
end FourSelmer.Tier
