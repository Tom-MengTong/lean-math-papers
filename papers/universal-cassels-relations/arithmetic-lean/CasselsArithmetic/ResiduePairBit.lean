module

public import CasselsArithmetic.ResiduePairTame
public import CasselsArithmetic.ResiduePairIso

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ResiduePair
open Primes Mixed
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
local notation "U" => KummerCoeff K 2
local notation "M" => X.TorsionCoeff 2
local notation "W" => X.torsionCoeffWeilPairing 2 (two_unit K)

def val₂ (K : Type) [Field K] [CharZero K] : KummerCoeff K 2 →+ F :=
  AddMonoidHom.mk' (fun u => if u = 0 then 0 else 1) (by
    intro a b
    by_cases t : a = 0
    · simp [t]
    by_cases d : b = 0
    · simp [d]
    rw [two_ext (natCard_kummerCoeff (two_unit K)) (show a = 0 ↔ b = 0 by simp [t,d]),
        twice_zero (natCard_kummerCoeff (two_unit K))]
    simp [d,show (1:F)+1 = 0 by decide])

theorem val₂_zero (z : U) : val₂ K z = 0 ↔ z = 0 := by
  change (if z = 0 then (0:F) else 1) = 0 ↔ _
  simp

theorem val₂_inj : Function.Injective (val₂ K) := by
  intro x y e
  exact two_ext (natCard_kummerCoeff (two_unit K)) (by rw [← val₂_zero,e,val₂_zero])

def bit (X : WeierstrassCurve K) [X.IsElliptic] : M →+ M →+ F :=
  AddMonoidHom.mk' (fun x => (val₂ K).comp (W x)) (by
    intro a b
    ext y
    simp)

theorem bit_val (x y : M) : bit X x y = val₂ K (W x y) := rfl

theorem bit_test {x : M} (e : x ≠ 0) : bit X x = test e := by
  ext y
  rw [bit_val,chip_weil e,test_eval]
  rcases binary (lineChip x y) with h|h
  · simp [h]
  · simp [h,val₂,mu2NegOne_ne_zero]

theorem symmetric (x y : M) : bit X x y = bit X y x := by
  by_cases e : x = 0
  · simp [e]
  by_cases f : y = 0
  · simp [f]
  rw [bit_test e,bit_test f,test_eval,test_eval]
  simp [lineChip,e,f,eq_comm]

theorem self (x : M) : bit X x x = 0 := by
  rw [bit_val,torsionCoeffWeilPairing_self,map_zero]

theorem other {x : M} (e : x ≠ 0) : ∃ y, bit X x y = 1 := by
  by_contra! h
  let a := fun b : F => if b = 0 then (0:M) else x
  have t : Function.Surjective a := by
    intro y
    have u := (binary _).resolve_right (h y)
    rw [bit_test e,test_ker] at u
    rcases u with rfl|rfl
    · exact ⟨0,rfl⟩
    exact ⟨1,by simp [a]⟩
  have i := Nat.card_le_card_of_surjective a t
  rw [X.natCard_torsionCoeff (two_unit K),Nat.card_eq_fintype_card,ZMod.card] at i
  exact (by decide : ¬(2:ℕ)^2 ≤ 2) i

theorem separate {x : M} (e : ∀ y, bit X y x = 0) : x = 0 := by
  by_contra f
  obtain ⟨y,a⟩ := other f
  exact one_ne_zero ((a.symm.trans (symmetric x y)).trans (e y))

end ResiduePair
end
end CasselsRelations.Arith
