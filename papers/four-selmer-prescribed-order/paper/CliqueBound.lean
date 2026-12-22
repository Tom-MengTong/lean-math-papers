import Degree

/-! Uniform clique counts, including all rounding and finite-size hypotheses. -/

open Finset Real
namespace FourSelmer
noncomputable section

/-- A common exponential loss for both directions. -/
def loss (δ γ : ℝ) (i : ℕ) := 2 * ((i : ℝ)^2 * δ + i * γ)

private theorem one_sub_exp {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/2) :
    exp (-2*x) ≤ 1-x := by
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  calc
    _ ≤ (2*x + 1) * (1-x) := by nlinarith
    _ ≤ exp (2*x) * (1-x) := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith)
    _ = _ := mul_comm _ _

private theorem coeff_lower (i : ℕ) {δ b γ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hg : b ≤ γ) :
    exp (-loss δ γ (i+1)) ≤ (1-b)*(1-δ)^i * exp (-loss δ γ i) := by
  have h := mul_le_mul (one_sub_exp hb hb')
    (pow_le_pow_left₀ (exp_pos _).le (one_sub_exp hd hd') i)
    (by positivity) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (exp_pos (-loss δ γ i)).le)
  rw [← Real.exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  unfold loss
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd]

private theorem coeff_upper (i : ℕ) {δ b γ : ℝ} (hd : 0 ≤ δ) (hb : 0 ≤ b)
    (hg : b*2^i ≤ γ) :
    ((1+δ)^i+b*2^i) * exp (loss δ γ i) ≤ exp (loss δ γ (i+1)) := by
  have h : (1+δ)^i+b*2^i ≤ exp (i*δ+γ) := by
    have ha : (1+δ)^i ≤ exp (i*δ) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp δ]) i
    rw [exp_add]
    calc
      _ ≤ exp (i*δ) + exp (i*δ) * γ := by
        refine add_le_add ha (hg.trans ?_)
        exact le_mul_of_one_le_left (le_trans (by positivity) hg)
          (one_le_exp_iff.mpr (by positivity))
      _ = exp (i*δ) * (γ+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le) ?_
  rw [← exp_add, exp_le_exp]
  have hγ : 0 ≤ γ := le_trans (by positivity) hg
  unfold loss
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd]

variable {n Z : ℕ} {δ b k : ℝ} {Q : Finset ℕ}

/-- This part only uses an exceptional-degree estimate on all large subsets. -/
theorem count_given_bad (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hk : 0 ≤ k)
    (hbad : ∀ S ⊆ Q, k ≤ (S.card : ℝ) → ((bad S δ).card : ℝ) ≤ b*S.card)
    (hs : 4^n*k ≤ (Q.card : ℝ)) :
    exp (-loss δ (b*2^n) n) * model n Q.card ≤ count n Q ∧
    count n Q ≤ exp (loss δ (b*2^n) n) * model n Q.card := by
  let γ := b*2^n
  suffices H : ∀ i ≤ n, ∀ T ⊆ Q, 4^i*k ≤ (T.card : ℝ) →
      exp (-loss δ γ i) * model i T.card ≤ count i T ∧
      count i T ≤ exp (loss δ γ i) * model i T.card from H n le_rfl Q (Subset.refl Q) hs
  intro i
  induction i with
  | zero =>
    intro _ T _ _
    simp [count,tuples,model,loss]
  | succ i ih =>
    intro hi T ht hsize
    have hk' : k ≤ 4^i*k := le_mul_of_one_le_left hk (one_le_pow₀ (by norm_num))
    rw [pow_succ', mul_assoc] at hsize
    have hh := count_step hd hd' (exp_pos (-loss δ γ i)).le (exp_pos (loss δ γ i)).le
      (by positivity : 0 ≤ 4^i*k) hsize (hbad T ht (by linarith))
      (fun S hS hcard => ih (by omega) S (Subset.trans hS ht) hcard)
    have hn : b ≤ γ := le_mul_of_one_le_right hb (one_le_pow₀ (by norm_num))
    have hpow : b*2^i ≤ γ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hb
    exact ⟨(mul_le_mul_of_nonneg_right (coeff_lower i hd hd' hb hb' hn)
      (model_nonneg _ (Nat.cast_nonneg _))).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right (coeff_upper i hd hb hpow)
      (model_nonneg _ (Nat.cast_nonneg _)))⟩

/-- The first use of Heath-Brown in §6, in finite form. The same C works for
all tuple lengths, pools and real thresholds. The inequality on b pays for
the exceptional vertices at the smallest permitted cardinality. -/
theorem clique_estimate (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z n : ℕ} {Q : Finset ℕ} {δ b k : ℝ},
      0 < Z → Pool Z Q → 0 ≤ δ → δ ≤ 1/2 → 0 ≤ b → b ≤ 1/2 →
      0 ≤ k → 2 ≤ δ*k → 4^n*k ≤ (Q.card : ℝ) →
      4 * C * ((Z : ℝ)*Z)^ε * (Z + (Z : ℝ)) ≤ b*(δ*k)^2 →
      exp (-loss δ (b*2^n) n) * model n Q.card ≤ count n Q ∧
      count n Q ≤ exp (loss δ (b*2^n) n) * model n Q.card := by
  obtain ⟨C,hC,H⟩ := bad_bound ε hε
  refine ⟨C,hC,?_⟩
  intro Z n Q δ b k hz hq hd hd' hb hb' hk hdk hs hC'
  refine count_given_bad hd hd' hb hb' hk ?_ hs
  intro S hS hs'
  have hq' : Pool Z S := fun q h => hq q (hS h)
  have hsk : δ*k ≤ δ*S.card := mul_le_mul_of_nonneg_left hs' hd
  have h := H hz hq' (hdk.trans hsk)
  have hpos : 0 < (δ*k)^2 := pow_pos (by linarith) 2
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ ((bad S δ).card : ℝ) * (δ*S.card)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsk 2) (by positivity)
    _ ≤ _ := h
    _ = (4*C*((Z : ℝ)*Z)^ε * (Z + (Z : ℝ))) * S.card := by ring
    _ ≤ b*(δ*k)^2 * S.card := mul_le_mul_of_nonneg_right hC' (by positivity)
    _ = _ := by ring

#print axioms count_given_bad
#print axioms clique_estimate
end
end FourSelmer
