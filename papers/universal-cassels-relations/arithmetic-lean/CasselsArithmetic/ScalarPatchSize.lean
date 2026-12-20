module

public import CasselsArithmetic.BalanceSize

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Balance

theorem unreduced {G : Type} [AddCommGroup G] (x : G) (e : x+x=0) (h : x ≠ 0) :
    Nat.card G = 2 * Nat.card (G ⧸ pairSub x e) := by
  let H := pairSub x e
  have j : Nat.card H = 2 := by
    apply (Nat.card_eq_two_iff' 0).mpr
    refine ⟨⟨x,Or.inr rfl⟩,fun z => h (congrArg Subtype.val z),?_⟩
    intro y hy
    exact Subtype.ext (Or.resolve_left y.property (fun z => hy (Subtype.ext z)))
  exact H.card_mul_index.symm.trans (congrArg₂ (· * ·) j H.index_eq_card)

end ScalarPatch
end
end CasselsRelations.Arith
