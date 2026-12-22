import CliqueBound

/-! The parameter choices of the manuscript: Z = exp(80h), i ≤ 2h,
δ = exp(-10h), ε = 1/20, threshold 4^i ceil(Z^(17/20)). -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

def cutoff (h : ℕ) : ℝ := exp (80*h)
def threshold (h : ℕ) : ℕ := ⌈(cutoff h) ^ (17/20 : ℝ)⌉₊
def tolerance (h : ℕ) : ℝ := exp (-10*h)
def paperLoss (h i : ℕ) : ℝ := 4 * (i : ℝ)^2 * tolerance h

theorem threshold_lower (h : ℕ) : exp (68*h) ≤ (threshold h : ℝ) := by
  unfold threshold cutoff
  refine le_trans ?_ (Nat.le_ceil _)
  rw [← Real.exp_mul]
  exact le_of_eq (congrArg _ (by ring))

theorem tolerance_small {h : ℕ} (hh : 1 ≤ h) :
    tolerance h ≤ 1/2 ∧ 2 ≤ tolerance h * (threshold h : ℝ) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  unfold tolerance
  constructor
  · rw [neg_mul,exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr
      (by linarith [add_one_le_exp (10*h : ℝ)])
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (threshold_lower h) (exp_pos _).le)
    rw [← exp_add]
    linarith [add_one_le_exp (-10*h+68*h : ℝ)]

/-- The factor 8 includes the diagonal loss of four and the two equal cutoffs. -/
theorem paper_budget (h : ℕ) {C : ℝ} (hc : 0 < C) :
    4*C*((⌊cutoff h⌋₊ : ℝ)*⌊cutoff h⌋₊)^(1/20 : ℝ) *
      ((⌊cutoff h⌋₊ : ℝ)+⌊cutoff h⌋₊) ≤
    (8*C*exp (-28*h)) * (tolerance h * (threshold h : ℝ))^2 := by
  have hz : 0 ≤ cutoff h := (exp_pos _).le
  have hf := Nat.floor_le hz
  have ht := threshold_lower h
  have hδ : 0 < tolerance h := exp_pos _
  calc
    _ ≤ 4*C*(cutoff h * cutoff h)^(1/20 : ℝ) * (cutoff h+cutoff h) := by
      apply mul_le_mul _ (add_le_add hf hf) (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (by positivity)
        (mul_self_le_mul_self (by positivity) hf) (by norm_num)
    _ = (8*C*exp (-28*h)) * (tolerance h * exp (68*h))^2 := by
      unfold cutoff tolerance
      rw [← exp_add,← Real.exp_mul,← exp_add,← Real.exp_nat_mul]
      rw [show ∀ t : ℝ, 4*C*exp ((80*t+80*t)*(1/20)) * (exp (80*t)+exp (80*t)) =
        8*C*(exp ((80*t+80*t)*(1/20))*exp (80*t)) by intro t; ring]
      rw [← exp_add, mul_assoc (8*C),← exp_add]
      push_cast
      congr 2
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht hδ.le) 2) (by positivity)

private theorem b_small {C : ℝ} {h i : ℕ} (hc : 0 < C)
    (hh : 8*C ≤ (h : ℝ)) (hi : i ≤ 2*h) :
    (8*C*exp (-28*h)) * 2^i ≤ tolerance h := by
  have he : (2:ℝ)^i ≤ exp (2*h) := by
    calc
      _ ≤ (exp 1)^i := pow_le_pow_left₀ (by norm_num)
        (by linarith [add_one_le_exp 1]) i
      _ ≤ _ := by
        rw [← exp_nat_mul,mul_one]
        exact exp_le_exp.mpr (by exact_mod_cast hi)
  have hh' : 8*C ≤ exp (16*h) :=
    hh.trans (by linarith [Nat.cast_nonneg (α := ℝ) h,add_one_le_exp (16*h : ℝ)])
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hh' (exp_pos _).le) he (by positivity) (by positivity)) ?_
  unfold tolerance
  rw [← exp_add,← exp_add]
  exact le_of_eq (congrArg _ (by ring))

/-- The uniform double inequality in the first half of the clique lemma, with
explicit error constant 4 and no asymptotic premise on the prime count. -/
theorem manuscript_clique : ∀ᶠ h : ℕ in atTop, ∀ i ≤ 2*h, ∀ Q : Finset ℕ,
    Pool ⌊cutoff h⌋₊ Q → (4 : ℕ)^i * threshold h ≤ Q.card →
    exp (-paperLoss h i) * model i Q.card ≤ count i Q ∧
    count i Q ≤ exp (paperLoss h i) * model i Q.card := by
  obtain ⟨C,hC,H⟩ := clique_estimate (1/20) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop ⌈8*C⌉₊] with h hh hhC
  intro i hi Q hq hs
  have hz : 0 < ⌊cutoff h⌋₊ := Nat.floor_pos.mpr
    (one_le_exp_iff.mpr (by positivity))
  have ht : 0 < tolerance h := exp_pos _
  obtain ⟨ht',hk⟩ := tolerance_small hh
  let b := 8*C*exp (-28*h)
  have hb : 0 < b := by unfold b; positivity
  have hbt : b*2^i ≤ tolerance h :=
    b_small hC ((Nat.le_ceil _).trans (by exact_mod_cast hhC)) hi
  have hbh : b ≤ 1/2 :=
    (le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^i)).trans (hbt.trans ht')
  have htup := H (n:=i) hz hq ht.le ht' hb.le hbh
    (Nat.cast_nonneg _) hk (by exact_mod_cast hs) (paper_budget h hC)
  have he : loss (tolerance h) (b*2^i) i ≤ paperLoss h i := by
    have hii : (i : ℝ) ≤ (i : ℝ)^2 := by
      exact_mod_cast (show i ≤ i^2 by nlinarith)
    unfold loss paperLoss
    nlinarith [mul_le_mul_of_nonneg_left hbt (Nat.cast_nonneg (α := ℝ) i),
      mul_le_mul_of_nonneg_right hii ht.le]
  have hm := model_nonneg i (Nat.cast_nonneg (α:=ℝ) Q.card)
  exact ⟨(mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg he)) hm).trans htup.1,
    htup.2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) hm)⟩

#print axioms paper_budget
#print axioms manuscript_clique
end
end FourSelmer
