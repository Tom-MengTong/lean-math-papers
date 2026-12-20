module

public import CasselsArithmetic.BinaryCountDual

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BinaryCount
open QuotientAddGroup
local notation "F" => ZMod 2
set_option maxHeartbeats 650000

variable {A B C T : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite T] [Nonempty T] [Finite B]

theorem cover (U : AddSubgroup C) [Finite U] (R : B →+ (A →+ F))
    (k : ∀ b : B, (2:ℕ) • b = 0)
    (separate : ∀ a : A, (∀ x, R x a = 0) → a = 0)
    (bound : Nat.card B ≤ Nat.card T) (cnt : Nat.card U ≤ Nat.card A)
    (v : T → C) (inj : Function.Injective v) (d : C → B)
    (silent : ∀ t, R (d (v t)) = 0)
    (same : ∀ t s, d (v t) = d (v s) → v t - v s ∈ U) :
    ∀ b, R b = 0 → ∃ t, d (v t) = b := by
  let f : T → R.ker := fun t => ⟨d (v t),silent t⟩
  let g := Function.invFun f
  have back (t : T) : f (g (f t)) = f t := Function.invFun_eq ⟨t,rfl⟩
  let j : T → R.ker × U := fun t =>
    (f t,⟨v t - v (g (f t)),same t _ (congrArg Subtype.val (back t).symm)⟩)
  have ij : Function.Injective j := by
    intro t s e
    have a : f t = f s := congrArg Prod.fst e
    have z : v t - v (g (f t)) = v s - v (g (f s)) :=
      congrArg (fun x => x.2.val) e
    rw [a] at z
    exact inj (sub_left_inj.mp z)
  have c : Nat.card T = Nat.card (R.ker × U) := by
    apply le_antisymm (Nat.card_le_card_of_injective j ij)
    rw [Nat.card_prod]
    exact (Nat.mul_le_mul_left (Nat.card R.ker) (cnt.trans (rank R k separate))).trans
      ((AddSubgroup.card_ker_mul_card_range R).le.trans bound)
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite (R.ker × U)
  have sur := ((Fintype.bijective_iff_injective_and_card j).mpr
    ⟨ij,by simpa only [Nat.card_eq_fintype_card] using c⟩).2
  intro b hb
  obtain ⟨x,hx⟩ := sur (⟨b,hb⟩,0)
  exact ⟨x,congrArg (fun x => x.1.val) hx⟩

end BinaryCount
end
end CasselsRelations.Arith
