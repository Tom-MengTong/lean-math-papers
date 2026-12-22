import PXUnits
import PXSize

/-! Distinguish all signed products already at the chosen places. -/
noncomputable section
open Module LinearMap TauCeti CasselsRelations.Arith FourSelmer.Flip
namespace FourSelmer.Signed
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 45000
open Patch ScalarPatch
variable {P : Finset Nat.Primes}

theorem visible (U V : Finset Nat.Primes) (i : U ⊆ P) (j : V ⊆ P)
    (h : ∀ p : Nat.Primes, p ∈ P → ∀ [Fact p.val.Prime],
      IsSquare ((num U : ℚ_[p.val]) * num V)) : U = V := by
  have sub (A B : Finset Nat.Primes) (u : A ⊆ P)
      (t : ∀ p : Nat.Primes, p ∈ P → ∀ [Fact p.val.Prime],
        IsSquare ((num A : ℚ_[p.val]) * num B)) : A ⊆ B := by
    intro p e
    let _ : Fact p.val.Prime := ⟨p.property⟩
    by_contra w
    exact no_square_norm (by rw [norm_mul,at_prime p e,away p w,mul_one]) (t p (u e))
  exact Finset.Subset.antisymm (sub U V i h)
    (sub V U j (fun p r _ => by rw [mul_comm]; exact h p r))

theorem inject_seed (P : Finset Nat.Primes) :
    Function.Injective (fun z : Seed P => vec P (seed z)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ e
  have z (i : Site P) := (value_eq_square _ _).mp
    (show atV (spot i) (seed (a,u)) = atV (spot i) (seed (b,v)) from congrFun e i)
  have r : IsSquare (algebraMap ℚ ℝ (seed (a,u):ℚ) * algebraMap ℚ ℝ (seed (b,v):ℚ)) := z none
  have h : 0 < (num u.val:ℝ) := by exact_mod_cast positive u.val
  have k : 0 < (num v.val:ℝ) := by exact_mod_cast positive v.val
  have m : a = b := by
    rw [seed_val,seed_val] at r
    cases a <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_neg,
      map_natCast,neg_mul,mul_neg] at r <;> first
      | rfl
      | exact (not_le.mpr (neg_neg_of_pos (mul_pos h k)) r.nonneg).elim
  subst b
  refine Prod.ext rfl ?_
  apply Subtype.ext
  apply visible u.val v.val (Finset.mem_powerset.mp u.property) (Finset.mem_powerset.mp v.property)
  intro p i inst
  have t : IsSquare (algebraMap ℚ ℚ_[p.val] (seed (a,u):ℚ) *
    algebraMap ℚ ℚ_[p.val] (seed (a,v):ℚ)) := z (some ⟨p,i⟩)
  rw [seed_val,seed_val] at t
  cases a <;> simpa only [Bool.false_eq_true,ite_false,ite_true,map_neg,map_natCast,
    neg_mul_neg] using t

theorem diagonal_size (P : Finset Nat.Primes) : P.card + 1 ≤ finrank F (diag P) := by
  let f : Seed P → diag P := fun z => ⟨vec P (seed z),mem_diag.mpr ⟨seed z,by
    intro p e
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact seed_unit z p e,rfl⟩⟩
  have i : Function.Injective f :=
    fun _ _ t => inject_seed P (congrArg Subtype.val t)
  have b := Nat.card_le_card_of_injective f i
  rw [count_exp ↥(diag P)] at b
  have e : Nat.card (Seed P) = 2^(P.card+1) := by
    simp only [Seed,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_coe,Finset.card_powerset,pow_succ']
  rw [e] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

theorem self_dual (ht : twoPrime ∈ P) :
    (form P).orthogonal (diag P) = diag P ∧ finrank F (diag P) = P.card+1 ∧
      finrank F (Box P) = 2 * (P.card+1) :=
  half (isotropic ht) (diagonal_size P)

#print axioms self_dual
end FourSelmer.Signed
