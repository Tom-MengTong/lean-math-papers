import Hybrid

/-! A row may have its own test and its own retained set. We take the
norm after summing the rows, separately at each ordered tuple. -/

open Finset
namespace FourSelmer.Replace
noncomputable section
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A Fourier coefficient is unaffected by changes in the current
and earlier arithmetic groups with the same displayed test. -/
theorem step_congr {x y : ArrayBits n ι} {i : Fin n}
    (h : ∀ j, i < j → x j = y j) (φ : ArrayBits n ι → ℂ) :
    step φ x i = step φ y i := by
  funext v
  exact congrArg mean (funext fun z => congrArg φ (slot_congr i x y z v h))

theorem step_absent {x : ArrayBits n ι} {i : Fin n} {j : ι}
    {φ : ArrayBits n ι → ℂ} {a : Bits ι} (ha : a j ≠ 0)
    (hφ : ∀ z, φ (z + Pi.single i (Pi.single j 1)) = φ z) :
    fourier (step φ x i) a = 0 := by
  refine fourier_absent ha fun v => congrArg mean (funext fun z => ?_)
  have h : slot i x z (v + Pi.single j 1) =
      slot i x z v + Pi.single i (Pi.single j 1) := by
    funext u
    by_cases hu : u = i
    · subst u; simp [slot]
    · simp [slot,hu]
  rw [h,hφ]

variable {P Y : Type}
def discrepancy (S : Y → Finset P) (c : P → ℂ)
    (φ : Y → P → ArrayBits n ι → ℂ) (x : Y → P → ArrayBits n ι) (y : Y) :=
  ∑ p ∈ S y, c p * (φ y p (x y p) - mean (φ y p))

def direction (S : Y → Finset P) (c : P → ℂ)
    (φ : Y → P → ArrayBits n ι → ℂ) (x : Y → P → ArrayBits n ι)
    (i : Fin n) (a : Bits ι) (y : Y) :=
  ∑ p ∈ S y, c p * (fourier (step (φ y p) (x y p) i) a * walsh a (x y p i))

theorem directions (S : Y → Finset P) (c : P → ℂ)
    (φ : Y → P → ArrayBits n ι → ℂ) (x : Y → P → ArrayBits n ι) (y : Y) :
    discrepancy S c φ x y =
      ∑ i, ∑ a ∈ univ.erase (0 : Bits ι), direction S c φ x i a y := by
  simp only [discrepancy,hybrid,mul_sum,direction]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- One direction estimate per group, uniformly over the nonzero
frequencies, implies the hybrid bound. Both sides are unnormalized. -/
theorem hybrid_bound (S : Y → Finset P) (c : P → ℂ)
    (φ : Y → P → ArrayBits n ι → ℂ) (x : Y → P → ArrayBits n ι)
    (T : Finset Y) {B : ℝ}
    (h : ∀ (i : Fin n) (a : Bits ι), a ≠ 0 →
      ∑ y ∈ T, ‖direction S c φ x i a y‖ ≤ B) :
    ∑ y ∈ T, ‖discrepancy S c φ x y‖ ≤ (n:ℝ) * ↑(2 ^ Fintype.card ι - 1 : ℕ) * B := by
  let A := univ.erase (0 : Bits ι)
  have hA : A.card = 2 ^ Fintype.card ι - 1 := by
    rw [show A = univ.erase (0 : Bits ι) by rfl,card_erase_of_mem (mem_univ _),card_univ]
    simp [Bits,Bit,ZMod.card]
  calc
    _ ≤ ∑ y ∈ T, ∑ i, ∑ a ∈ A, ‖direction S c φ x i a y‖ := by
      refine sum_le_sum fun y _ => ?_
      rw [directions]
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ = ∑ i, ∑ a ∈ A, ∑ y ∈ T, ‖direction S c φ x i a y‖ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _i : Fin n, ∑ _a ∈ A, B :=
      sum_le_sum fun i _ => sum_le_sum fun a ha => h i a (mem_erase.mp ha).1
    _ = _ := by simp only [sum_const,nsmul_eq_mul,hA,card_univ,Fintype.card_fin,mul_assoc]

#print axioms hybrid_bound
#print axioms step_absent
end
end FourSelmer.Replace
