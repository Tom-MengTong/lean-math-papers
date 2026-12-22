import NRScale

/-! The parity weight is the sum of the unit-class densities divided
by the old divisors, normalized once for all heights. -/
open Finset Filter Real Topology FourSelmer.Sieve FourSelmer.Walk FourSelmer.Natural
noncomputable section
namespace FourSelmer.Change

abbrev Parity := Index → Bool
def response (b : Parity) (i : Index) := branch (b i).toNat
def evenWeight (B : ℕ) (b : Parity) (i : Index) := if b i then 0 else Sieve.weight B i
def ratio (B : ℕ) (b : Parity) := (∑ i ∈ cells B, evenWeight B b i)/mass B

variable {B : ℕ} (L : Level B) (b : Parity)
include L

theorem ratio_range : ratio B b ∈ Set.Icc (0:ℝ) 1 := by
  have p := mass_pos L
  refine ⟨div_nonneg (sum_nonneg fun i _ => ?_) p.le,(div_le_one p).2 ?_⟩
  · unfold evenWeight
    split <;> first | exact le_rfl | exact weight_nn _ _
  apply sum_le_sum
  intro i _
  unfold evenWeight
  split <;> first | exact le_rfl | exact weight_nn _ _

theorem blend_bounds (U : Set Path) : blend (ratio B b) U ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨p,q⟩ := ratio_range L b
  have r := sub_nonneg.mpr q
  obtain ⟨e,f⟩ := branch_bounds 0 U
  obtain ⟨g,h⟩ := branch_bounds 1 U
  refine ⟨add_nonneg (mul_nonneg p e) (mul_nonneg r g),?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left f p) (mul_le_mul_of_nonneg_left h r)).trans_eq
    (by ring)

theorem discrepancy (i : Index) (U : Set Path) :
    |response b i U-blend (ratio B b) U| ≤ 1 := by
  obtain ⟨p,q⟩ := blend_bounds L b U
  obtain ⟨v,w⟩ := branch_bounds (b i).toNat U
  unfold response
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem centered (U : Set Path) :
    ∑ i ∈ cells B, Sieve.weight B i * (response b i U-blend (ratio B b) U) = 0 := by
  have h (i : Index) : Sieve.weight B i * (response b i U-blend (ratio B b) U) =
      evenWeight B b i * (branch 0 U - branch 1 U) +
      Sieve.weight B i * (branch 1 U-blend (ratio B b) U) := by
    cases a : b i <;> simp [response,evenWeight,a]; ring
  simp only [h,Finset.sum_add_distrib,← Finset.sum_mul]
  have e : (∑ i ∈ cells B, evenWeight B b i) = ratio B b * mass B :=
    (div_mul_cancel₀ _ (mass_pos L).ne').symm
  rw [e,blend]
  unfold mass
  ring

#print axioms ratio_range
#print axioms centered
end FourSelmer.Change
