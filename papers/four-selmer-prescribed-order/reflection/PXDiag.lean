import PXProduct
import PXSmall
import OddSign
import PadUnit

/-! The rational S-units map to an isotropic subspace, with both signs. -/
noncomputable section
open Module LinearMap TauCeti CasselsRelations.Arith FourSelmer.Flip
namespace FourSelmer.Signed
set_option maxHeartbeats 600000
open Patch

lemma two_away {P : Finset Nat.Primes} (ht : twoPrime ∈ P) (p : Nat.Primes)
    (h : p ∉ P) : p.val ≠ 2 := fun e => h ((show p = twoPrime from Subtype.ext e).symm ▸ ht)

def unitAt (p : Nat.Primes) (u : ℚˣ) : Prop :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  ‖algebraMap ℚ ℚ_[p.val] u.val‖ = 1

def supported (P : Finset Nat.Primes) (a : ℚˣ) : Prop :=
  ∀ p, p ∉ P → unitAt p a

def diag (P : Finset Nat.Primes) : Submodule F (Box P) :=
  AddSubgroup.toZModSubmodule 2 {
    carrier := {x | ∃ a : ℚˣ, supported P a ∧ vec P a = x}
    zero_mem' := by
      refine ⟨1,fun p _ => ?_,?_⟩
      · simp [unitAt]
      · funext i
        simp [vec,atV,v_one]
    add_mem' := by
      rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      refine ⟨a*b,fun p h => ?_,?_⟩
      · have s := ha p h
        have t := hb p h
        let _ : Fact p.val.Prime := ⟨p.property⟩
        unfold unitAt at s t ⊢
        simp only [Units.val_mul,map_mul,norm_mul,s,t,one_mul]
      · funext i
        simp only [vec,atV,map_mul,v_mul,Pi.add_apply]
    neg_mem' := by
      rintro _ ⟨a,ha,rfl⟩
      refine ⟨a,ha,?_⟩
      exact eq_neg_of_add_eq_zero_left (by
        rw [←two_smul F, show (2:F) = 0 by decide,zero_smul])
  }

theorem mem_diag {P : Finset Nat.Primes} {x : Box P} :
    x ∈ diag P ↔ ∃ a : ℚˣ, supported P a ∧ vec P a = x := Iff.rfl

#print axioms mem_diag
end FourSelmer.Signed
