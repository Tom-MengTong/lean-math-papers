import MSPull
import MarkedCurve

/-! Use the radical on full 2-Selmer directly, without asking for a
pairing on a perfect quotient of the entire locally trivial group. -/
open FourSelmer.Chart FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.Tier
variable {K : Type} [Field K] (W : WeierstrassCurve K) {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
  {κ : Type} {J : κ → Type} [∀ i, Field (J i)] [∀ i, Algebra K (J i)]
  (σ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (J i))

attribute [local instance] selModule

structure FirstPair where
  B : forms F (sel W τ σ 2)
  rad : (sel W τ σ 2).subtype '' (LinearMap.ker B.val : Set _) =
      down W '' (sel W τ σ 4 : Set _)

namespace FirstPair
variable [W.IsElliptic] (D : FirstPair W τ σ)
  (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))
  {a b : ℕ} (m : marking W τ σ a b)

include D h₂ h₄ in
theorem kills (x : sel W τ σ 2) (e : shaMap W τ σ x = 0) :
    D.B.val x = 0 := by
  have hx : x.val ∈ down W '' (sel W τ σ 4 : Set _) :=
    (lift_iff W τ σ h₂ h₄ _).mpr ⟨x.property,0,(localSha W τ σ).zero_mem,
      (smul_zero _).trans (congrArg Subtype.val e).symm⟩
  rw [←D.rad] at hx
  obtain ⟨y,hy,he⟩ := hx
  obtain rfl : y = x := Subtype.ext he
  exact hy

include D h₂ h₄ in
theorem size :
    Nat.card (down W '' (sel W τ σ 4 : Set _)) =
      4 * Nat.card (radical (m.restriction D.B)) := by
  have e : Nat.card (down W '' (sel W τ σ 4 : Set _)) = Nat.card (LinearMap.ker D.B.val) := by
    rw [←D.rad,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ (show Function.Injective
      (sel W τ σ 2).subtype from Subtype.val_injective)]
    rfl
  exact e.trans (m.restrict_count _ (kills W τ σ D h₂ h₄))

include D h₂ h₄ in
theorem read [DecidableEq K]
    (tors : ∀ (k : W.toAffine.Point →+ (localSha W τ σ).comap (forget W 2)),
      (∀ x, k x = 0 ↔ ∃ y, (2:ℕ) • y = x) →
      Nat.card (k '' {t | (2:ℕ) • t = 0}) = 4) :
    (sampleRow W τ σ).r = a+b ∧
      2^(sampleRow W τ σ).j = Nat.card (radical (m.restriction D.B)) := by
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
      (hj.symm.trans (size W τ σ D h₂ h₄ m))

#print axioms kills
#print axioms read
end FirstPair
end FourSelmer.Tier
