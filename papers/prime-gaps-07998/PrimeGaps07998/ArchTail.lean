import PrimeGaps07998.Poisson

/-! Geometric resummation on the support, with an explicit uniform
integrable majorant. The test need not have a fixed support as x varies. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.PositiveSide
open Complex MeasureTheory Filter

def Away (k : ℝ → ℂ) (y : ℝ) := ∀ u, u < y → k u = 0

theorem Away.right {k : ℝ → ℂ} {y : ℝ} (hk : Away k y) (hy : 1 ≤ y) :
    RightSided k := fun u hu => hk u (lt_of_le_of_lt hu (zero_lt_one.trans_le hy))

def density (u : ℝ) := Real.exp (-(5/2)*u) / (1 - Real.exp (-2*u))

def piece (k : ℝ → ℂ) (j : ℕ) (u : ℝ) : ℂ :=
  k u * ↑(Real.exp (-(2*index j)*u))

theorem geometric (n : ℕ) (u : ℝ) :
    Real.exp (-(2*index (n+1))*u) = Real.exp (-(5/2)*u) * Real.exp (-2*u)^n := by
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  simp only [index,Nat.cast_add,Nat.cast_one]
  ring

theorem small_exp {u : ℝ} (hu : 1 ≤ u) : Real.exp (-2*u) ≤ 1/2 := by
  rw [neg_mul,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith [Real.add_one_le_exp (2*u)]

theorem density_bound {y u : ℝ} (hy : 1 ≤ y) (hu : y ≤ u) :
    |density u| ≤ 2 * Real.exp (-(5/2)*y) := by
  have h1 := small_exp (hy.trans hu)
  have h2 : 0 < 1-Real.exp (-2*u) := by linarith
  rw [density,abs_of_pos (div_pos (Real.exp_pos _) h2),div_le_iff₀ h2]
  refine (Real.exp_le_exp.mpr (show -(5/2)*u ≤ -(5/2)*y by linarith)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(5/2)*y)).le]

theorem piece_bound {k : ℝ → ℂ} {y : ℝ} (hy : 1 ≤ y) (hr : Away k y) (n : ℕ) (u : ℝ) :
    ‖piece k (n+1) u‖ ≤ ‖k u‖ * (1/2:ℝ)^n := by
  by_cases hu : u < y
  · simp [piece,hr u hu]
  have h := hy.trans (le_of_not_gt hu)
  rw [piece,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),geometric]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith))).trans
    (pow_le_pow_left₀ (Real.exp_pos _).le (small_exp h) _)

theorem piece_sum {k : ℝ → ℂ} {y : ℝ} (hy : 1 ≤ y) (hr : Away k y) (u : ℝ) :
    HasSum (fun n => piece k (n+1) u) (k u * ↑(density u)) := by
  by_cases hu : u < y
  · simp [piece,hr u hu]
  have ht := small_exp (hy.trans (le_of_not_gt hu))
  have hs := (hasSum_geometric_of_lt_one (Real.exp_pos (-2*u)).le
    (show Real.exp (-2*u) < 1 by linarith)).mul_left (Real.exp (-(5/2)*u))
  simp_rw [piece,geometric]
  rw [density,div_eq_mul_inv]
  exact (hs.map ofRealCLM continuous_ofReal).mul_left _

theorem tail_sum {k : ℝ → ℂ} {y : ℝ} (hk : Test k) (hy : 1 ≤ y) (hr : Away k y) :
    HasSum (fun n => ∫ u, piece k (n+1) u) (∫ u, k u * (density u:ℂ)) := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine hasSum_integral_of_dominated_convergence (F := fun n => piece k (n+1))
    (fun n u => ‖k u‖ * (1/2:ℝ)^n) ?_
    (fun n => Eventually.of_forall (piece_bound hy hr n))
    (Eventually.of_forall fun u => (h.mul_left ‖k u‖).summable) ?_
    (Eventually.of_forall (piece_sum hy hr))
  · intro n
    apply Continuous.aestronglyMeasurable
    unfold piece
    exact hk.diff.continuous.mul (by fun_prop)
  · exact (hk.integ.norm.mul_const _).congr (Eventually.of_forall fun u =>
      (h.mul_left ‖k u‖).tsum_eq.symm)

end PrimeGaps.PositiveSide
