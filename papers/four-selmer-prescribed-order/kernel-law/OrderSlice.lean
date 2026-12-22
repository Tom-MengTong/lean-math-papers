import LimitTV
open Finset Filter Topology
noncomputable section
namespace FourSelmer.Flip
local notation "q" => ((2:ℝ)⁻¹)

theorem mu_mass : HasSum mu 1 := by
  have h := ((parity_mass 0).add (parity_mass 1)).mul_left ((2:ℝ)⁻¹)
  convert h using 1
  · funext j
    simp only [parityLaw]
    split_ifs <;> first | ring1 | omega
  · norm_num

lemma mu_nonneg (j : ℕ) : 0 ≤ mu j := by
  have h := parity_nonneg j j
  simp [parityLaw] at h
  linarith

lemma limit_cell (r j : ℕ) :
    |(law r j:ℝ) - parityLaw r j| ≤ 4/3*q^r := by
  exact le_trans (single_le_sum (f := fun i => |(law r i:ℝ) - parityLaw r i|)
    (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_self j))) (limit_range r (j+1))

/-- Along a prescribed order, both parities occur. The factor two survives. -/
theorem slice_cell {m j : ℕ} (h : j ≤ 2*m) :
    |(law (2*m-j) j:ℝ) - 2*mu j| ≤ 4/3*q^(2*m-j) := by
  simpa only [parityLaw,ite_eq_left (show j%2 = (2*m-j)%2 by omega)] using limit_cell (2*m-j) j

lemma d_upper (r : ℕ) : (D r:ℝ) ≤ 1 := by
  induction r with
  | zero => simp [D]
  | succ n ih =>
    rw [show (D (n+1):ℝ) = (D n:ℝ)*(1-q^(n+1)) by simp [D,prod_range_succ]]
    nlinarith [D_bounds.1 n,show 0 ≤ q^(n+1) by positivity]

lemma law_tail (r j : ℕ) : (law r j:ℝ) ≤ 16*q^j.choose 2 := by
  rw [paper_kernel]
  split
  · push_cast
    have hd := D_bounds.1 j
    have he := E_bounds.1 ((r-j)/2)
    rw [div_le_iff₀ (mul_pos (by linarith : 0 < (D j:ℝ)) (by linarith : 0 < (E ((r-j)/2):ℝ)))]
    rw [mul_comm (16:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((d_upper _).trans (by nlinarith)) (by positivity)
  · simp only [Rat.cast_zero]; positivity

lemma mu_tail (j : ℕ) : 2*mu j ≤ 16*q^j.choose 2 := by
  simpa [parityLaw] using
    (le_of_tendsto (law_limit j j) (Eventually.of_forall fun n => law_tail (j+2*n) j))
#print axioms mu_mass
#print axioms slice_cell
#print axioms mu_tail
end FourSelmer.Flip
