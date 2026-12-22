import ZeroProjection
import Mathlib.Algebra.Module.ZMod

namespace FourSelmer.GroupType
variable {H : Type} [AddCommGroup H]

def elementary (H : Type) [AddCommGroup H] : Prop :=
  ∀ n : ℕ, ∀ x : H, (2^n:ℕ) • x = 0 → (2:ℕ) • x = 0

theorem elementary_iff : elementary H ↔ ∀ x : H, (4:ℕ) • x = 0 → (2:ℕ) • x = 0 := by
  refine ⟨fun h => h 2,fun h n => ?_⟩
  induction n with
  | zero =>
    intro x hx
    simp at hx
    simp [hx]
  | succ n ih =>
    intro x hx
    rw [pow_succ,mul_smul] at hx
    apply h
    rw [show (4:ℕ) = 2*2 by decide,mul_smul]
    exact ih _ hx

/-- The subgroup of all elements killed by some power of two. -/
def primary (H : Type) [AddCommGroup H] : AddSubgroup H where
  carrier := {x | ∃ n : ℕ, (2^n:ℕ) • x = 0}
  zero_mem' := ⟨0,by simp⟩
  neg_mem' := by
    rintro x ⟨n,h⟩
    exact ⟨n,by rw [smul_neg,h,neg_zero]⟩
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,k⟩
    exact ⟨n+m,by rw [smul_add,pow_add,mul_smul,mul_smul,k,smul_zero,smul_comm,h,smul_zero,zero_add]⟩

theorem primary_eq (h : elementary H) :
    primary H = AddSubgroup.torsionBy H (↑(2:ℕ)) := by
  ext x
  rw [AddSubgroup.torsionBy.nsmul_iff]
  exact ⟨fun ⟨n,hn⟩ => h n _ hn,fun hn => ⟨1,hn⟩⟩
#print axioms primary_eq
end FourSelmer.GroupType
