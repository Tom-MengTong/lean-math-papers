module

public import CasselsMoments.Signs

@[expose] public section

/-! Connect the finite sums to a signed recursion of any finite length. -/
namespace CasselsMoments
open Module Finset
noncomputable section

/-- Numerical data of one block. Only the correction may have either sign. -/
structure Step where
  old : ℚ
  newSize : ℚ
  testKernel : ℚ
  growth : ℚ
  reciprocal : ℚ
  error : ℚ
  old_pos : 0 < old
  new_pos : 0 < newSize
  growth_pos : 0 < growth
  reciprocal_pos : 0 < reciprocal
  lo : reciprocal * old ≤ testKernel
  hi : testKernel ≤ old
  block : newSize * old ≤ growth * testKernel^2
  split : testKernel = reciprocal * old + (1-reciprocal) + error

/-- Realize all the hypotheses of a step from an actual binary alternating form.
The order of the enlarged block is unrestricted, and T can be zero. -/
def fromForm {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    (B : V →ₗ[F] Module.Dual F V) (O T : Submodule F V) (alt : ∀ x, B x x = 0) :
    Step := by
  classical
  have h := block_dimensions B O T alt
  have hs := h.1
  have ht := h.2.1
  have hb := h.2.2
  refine {
    old := size (oldRad B O)
    newSize := size (LinearMap.ker B)
    testKernel := size (LinearMap.ker (cross B O T))
    growth := 2 ^ (finrank F V - finrank F O)
    reciprocal := (size T)⁻¹
    error := correction B O T
    old_pos := size_pos _
    new_pos := size_pos _
    growth_pos := by positivity
    reciprocal_pos := inv_pos.mpr (size_pos _)
    lo := ?_
    hi := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hs
    block := ?_
    split := decompose B O T }
  · rw [inv_mul_le_iff₀ (size_pos T), mul_comm]
    unfold size
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ht
  · unfold size
    rw [← pow_add, ← pow_mul, ← pow_add, mul_comm _ 2]
    exact pow_le_pow_right₀ (by norm_num) hb

def Step.I (b : Step) (n : ℕ) := cost n b.growth b.reciprocal
def Step.M (b : Step) (n : ℕ) := mult n b.growth b.reciprocal
def Step.signed (b : Step) (n : ℕ) :=
  signedTerm n b.growth b.reciprocal b.old b.error

theorem Step.bound (b : Step) (n : ℕ) :
    b.newSize^(n+1) ≤ b.I n + b.M n * b.old^(n+1) + b.signed n :=
  moment_step n b.old_pos b.new_pos.le b.growth_pos.le b.reciprocal_pos
    b.lo b.hi b.block b.split

theorem Step.mult_nonneg (b : Step) (n : ℕ) : 0 ≤ b.M n := by
  have := b.growth_pos
  have := b.reciprocal_pos
  unfold Step.M mult
  positivity

/-- w = signed terms gives Q, w = 0 gives the deterministic recursion A. -/
def run (b : ℕ → Step) (n : ℕ) (initial : ℚ) (w : ℕ → ℚ) : ℕ → ℚ
  | 0 => initial
  | i+1 => (b i).I n + (b i).M n * run b n initial w i + w i

variable (b : ℕ → Step) (n : ℕ) (initial : ℚ)

def majorant := run b n initial (fun i => (b i).signed n)
def baseline := run b n initial (fun _ => 0)

/-- Each shared boundary has the same radical size on both sides.
No independence or positivity of the signed terms is assumed. -/
theorem pointwise (Z : ℕ → ℚ) (s : ℕ) (h0 : Z 0 ^ (n+1) ≤ initial)
    (link : ∀ i < s, (b i).old = Z i ∧ (b i).newSize = Z (i+1)) :
    Z s ^ (n+1) ≤ majorant b n initial s := by
  induction s with
  | zero => exact h0
  | succ s ih =>
    obtain ⟨ho, hn⟩ := link s (Nat.lt_succ_self _)
    have prev := ih (fun i hi => link i (Nat.lt_succ_of_lt hi))
    have step := (b s).bound n
    rw [ho, hn] at step
    exact step.trans (add_le_add_left
      (add_le_add_right (mul_le_mul_of_nonneg_left prev ((b s).mult_nonneg n)) _) _)

theorem pointwise_nonnegative (Z : ℕ → ℚ) (s : ℕ) (hz : 0 ≤ Z s)
    (h0 : Z 0 ^ (n+1) ≤ initial)
    (link : ∀ i < s, (b i).old = Z i ∧ (b i).newSize = Z (i+1)) :
    0 ≤ majorant b n initial s := (pow_nonneg hz _).trans (pointwise b n initial Z s h0 link)

/-- Expansion with the *later* multipliers only. -/
theorem expansion (s : ℕ) :
    majorant b n initial s - baseline b n initial s =
      ∑ j ∈ range s, (b j).signed n * ∏ i ∈ Ico (j+1) s, (b i).M n := by
  induction s with
  | zero => simp [majorant, baseline, run]
  | succ s ih =>
    have hsum : (∑ j ∈ range s, (b j).signed n * ∏ i ∈ Ico (j+1) (s+1), (b i).M n) =
        (majorant b n initial s - baseline b n initial s) * (b s).M n := by
      rw [ih, sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [prod_Ico_succ_top (show j+1 ≤ s from mem_range.mp hj), mul_assoc]
    rw [sum_range_succ, hsum, Ico_self, prod_empty]
    simp only [majorant, baseline, run]
    ring

end
end CasselsMoments
