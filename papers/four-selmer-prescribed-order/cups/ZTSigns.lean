import CasselsArithmetic.ScalarPatchProducts

/-! Both signs are needed. For a finite set S, the two axes together
carry exactly 4^(#S+1) distinct global signed squareclass pairs. -/
noncomputable section
open CasselsRelations.Arith Classical
namespace FourSelmer.Patch
open ScalarPatch

abbrev Seed (S : Finset Nat.Primes) := Bool × ↥S.powerset
abbrev Seeds (S : Finset Nat.Primes) := Seed S × Seed S

theorem pool_count (S : Finset Nat.Primes) :
    Nat.card (Seeds S) = 4^(S.card+1) := by
  simp only [Seeds,Seed,Fintype.card_prod,Nat.card_eq_fintype_card,
    Fintype.card_bool,Fintype.card_coe,Finset.card_powerset]
  rw [show 4 = 2*2 by rfl,mul_pow,pow_succ']

variable {S : Finset Nat.Primes}

def seed (z : Seed S) : ℚˣ :=
  let a := Units.mk0 (num z.2.val : ℚ) (by exact_mod_cast (positive z.2.val).ne')
  if z.1 then -a else a

theorem seed_val (z : Seed S) : (seed z : ℚ) =
    if z.1 then -(num z.2.val:ℚ) else (num z.2.val:ℚ) := by
  unfold seed
  split <;> rfl

theorem distinguish : Function.Injective (fun z : Seed S => value (seed z)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ e
  have r := (value_eq_square _ _).mp e
  have h : 0 < (num u.val:ℚ) := by exact_mod_cast positive u.val
  have j : 0 < (num v.val:ℚ) := by exact_mod_cast positive v.val
  rw [seed_val,seed_val] at r
  cases a <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    neg_neg,neg_mul,mul_neg] at r
  · exact Prod.ext rfl (Subtype.ext (separate_sets _ _ r))
  · exact (not_le.mpr (neg_neg_of_pos (mul_pos h j)) r.nonneg).elim
  · exact (not_le.mpr (neg_neg_of_pos (mul_pos h j)) r.nonneg).elim
  exact Prod.ext rfl (Subtype.ext (separate_sets _ _ r))

theorem seed_unit (z : Seed S) (p : Nat.Primes) [Fact p.val.Prime] (e : p ∉ S) :
    ‖algebraMap ℚ ℚ_[p.val] (seed z:ℚ)‖ = 1 := by
  have q : p ∉ z.2.val := fun i => e (Finset.mem_powerset.mp z.2.property i)
  rw [seed_val]
  split <;> simp only [map_neg,norm_neg,map_natCast,away p q]

#print axioms distinguish
#print axioms pool_count
end FourSelmer.Patch
