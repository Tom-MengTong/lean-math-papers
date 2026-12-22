import ZTSizes
import PXAlgebra
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity

/-! The additive Hilbert symbol on the *cohomology* square-class space.
Use the same definition at all places. -/
noncomputable section
open TauCeti CasselsRelations.Arith FourSelmer.Flip
namespace FourSelmer.Signed
open Patch

def bitOf (z : ℤˣ) : F := if z = 1 then 0 else 1

lemma bit_mul (a b : ℤˣ) : bitOf (a*b) = bitOf a + bitOf b := by
  rcases Int.units_eq_one_or a with rfl|rfl <;>
    rcases Int.units_eq_one_or b with rfl|rfl <;> decide

lemma square {K : Type} [Field K] (a : Kˣ) :
    IsSquare a ↔ IsSquare (a:K) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  rintro ⟨x,h⟩
  have n : x ≠ 0 := by
    intro e
    exact a.ne_zero (by rw [h,e,zero_mul])
  exact ⟨Units.mk0 x n,Units.ext h⟩

variable {K : Type} [Field K] [CharZero K]

lemma v_mul (a b : Kˣ) : value (a*b) = value a + value b := by
  unfold value
  rw [map_mul]
  rfl

lemma v_one : value (1:Kˣ) = 0 := by simp [value]

lemma square_pair (u v : Kˣ) (e : value u = value v) : IsSquare (u*v) :=
  (square _).mpr ((value_eq_square _ _).mp e)

def pairBit (x y : ScalarH K) : F :=
  bitOf (hilbertSymbol (Classical.choose (value_onto x)) (Classical.choose (value_onto y)))

lemma read_bit (a b : Kˣ) : pairBit (value a) (value b) = bitOf (hilbertSymbol a b) :=
  congrArg bitOf (hilbertSymbol_congr_sq _ _ _ _
    (square_pair _ _ (Classical.choose_spec (value_onto _)))
    (square_pair _ _ (Classical.choose_spec (value_onto _))))

lemma read_zero (a b : Kˣ) :
    pairBit (value a) (value b) = 0 ↔ hilbertSymbol a b = 1 := by
  rw [read_bit,bitOf]
  simp

lemma pair_comm (x y : ScalarH K) : pairBit x y = pairBit y x := by
  rw [pairBit,pairBit,hilbertSymbol_comm]

lemma pair_zero (x : ScalarH K) : pairBit (0 : ScalarH K) x = 0 := by
  obtain ⟨u,rfl⟩ := value_onto x
  rw [← v_one (K:=K),read_zero]
  exact hilbertSymbol_eq_one_of_isSquare_left (by exact ⟨1,by simp⟩) _

lemma pair_neg (u : Kˣ) : pairBit (value u) (value (-u)) = 0 := by
  rw [read_zero,hilbertSymbol_eq_one_iff]
  exact ⟨0,1,by simp⟩

lemma pair_st (u v : Kˣ) (e : (u:K) + v = 1) :
    pairBit (value u) (value v) = 0 := by
  rw [read_zero,hilbertSymbol_eq_one_iff]
  exact ⟨1,1,by rw [one_pow, mul_one, ← e]; ring⟩

lemma real_neg : pairBit (value (-1:ℝˣ)) (value (-1:ℝˣ)) ≠ 0 := by
  intro e
  obtain ⟨x,y,h⟩ := (hilbertSymbol_eq_one_iff _ _).mp ((read_zero _ _).mp e)
  simp at h
  nlinarith [sq_nonneg x,sq_nonneg y]

lemma real_alt (x : ScalarH ℝ) : x = 0 ∨ x = value (-1:ℝˣ) := by
  obtain ⟨u,rfl⟩ := value_onto x
  exact signed_value u

lemma pair_real (x y z : ScalarH ℝ) :
    pairBit (x+y) z = pairBit x z + pairBit y z := by
  rcases real_alt x with rfl|rfl
  · simp only [pair_zero,zero_add]
  rcases real_alt y with rfl|rfl
  · simp only [pair_zero,add_zero]
  rw [← v_mul,neg_mul_neg,one_mul,v_one,pair_zero,CharTwo.add_self_eq_zero]

lemma pair_pad (x y z : ScalarH K) [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    pairBit (x+y) z = pairBit x z + pairBit y z := by
  obtain ⟨a,rfl⟩ := value_onto x
  obtain ⟨b,rfl⟩ := value_onto y
  obtain ⟨c,rfl⟩ := value_onto z
  rw [← v_mul,read_bit,read_bit,read_bit,
    hilbertSymbol_mul_left (by norm_num : (2:K) ≠ 0),bit_mul]

lemma sep_pad (x : ScalarH K) [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (h : ∀ y, pairBit x y = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := value_onto x
  by_contra e
  obtain ⟨b,hb⟩ := exists_hilbertSymbol_eq_neg_one (by norm_num : (2:K) ≠ 0)
    (a:=a) (fun k => e ((scalar_zero _).mpr ((square _).mp k)))
  have := (read_zero a b).mp (h _)
  rw [hb] at this
  exact (by decide : (-1:ℤˣ) ≠ 1) this

#print axioms pair_real
#print axioms sep_pad
end FourSelmer.Signed
