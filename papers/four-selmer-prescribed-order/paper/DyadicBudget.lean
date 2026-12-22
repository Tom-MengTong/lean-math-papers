import PaperScale
import LongDyadic

/-! Summing the middle and long dyadic estimates uniformly in the divisors. -/

open Finset Real
namespace FourSelmer
noncomputable section

def firstCut (h : ℕ) : ℕ := ⌊exp (8*h)⌋₊

private theorem first_lower {h : ℕ} (hh : 1 ≤ h) :
    exp (8*h) ≤ 2*(firstCut h : ℝ) := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hf : exp (8*h) < (firstCut h : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith [add_one_le_exp (8*h : ℝ)]

private theorem mid_factor {h T : ℕ} (hh : 1 ≤ h) (ht : (T : ℝ) ≤ exp (240*h)) :
    (((2*T : ℕ):ℝ)*⌊cutoff h⌋₊)^(1/100:ℝ) ≤ exp (4*h) := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hz : (⌊cutoff h⌋₊ : ℝ) ≤ exp (80*h) := Nat.floor_le (exp_pos _).le
  have h₂ : (2:ℝ) ≤ exp (80*h) := by linarith [add_one_le_exp (80*h : ℝ)]
  push_cast
  calc
    _ ≤ (exp (80*h)*exp (240*h)*exp (80*h))^(1/100:ℝ) := by
      apply rpow_le_rpow (by positivity) _ (by norm_num)
      exact mul_le_mul (mul_le_mul h₂ ht (by positivity) (by positivity))
        hz (by positivity) (by positivity)
    _ = _ := by
      rw [← exp_add,← exp_add,← Real.exp_mul]
      congr 1
      ring

private theorem mid_length {h T : ℕ} (hh : 1 ≤ h) (ht : firstCut h ≤ T) :
    ((2*T : ℕ) : ℝ)+⌊cutoff h⌋₊ ≤ 4*exp (72*h)*T := by
  have hl : exp (8*h) ≤ 2*(T : ℝ) :=
    (first_lower hh).trans (by gcongr)
  have hz : (⌊cutoff h⌋₊ : ℝ) ≤ exp (80*h) := Nat.floor_le (exp_pos _).le
  have h0 := mul_le_mul_of_nonneg_right
    (one_le_exp_iff.mpr (by positivity : 0 ≤ 72*(h : ℝ))) (Nat.cast_nonneg (α:=ℝ) T)
  have hu := mul_le_mul_of_nonneg_left hl (exp_pos (72*h)).le
  rw [← exp_add,show (72:ℝ)*h+8*h=80*h by ring] at hu
  push_cast
  linarith

private theorem long_cost {T h : ℕ} {N : ℝ} (ht : exp (240*h) ≤ (T:ℝ))
    (hn : exp (78*h) ≤ N) :
    9 * (N * T + N^2 * (⌊cutoff h⌋₊ : ℝ)^2) ≤ 18*exp (-2*h)*T*N^2 := by
  have hn0 := (exp_pos _).le.trans hn
  have h₁ : 1 ≤ exp (-2*h)*N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (exp_pos _).le)
    rw [← exp_add]
    exact one_le_exp_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) h])
  have h₂ : (⌊cutoff h⌋₊ : ℝ)^2 ≤ exp (-2*h)*(T:ℝ) := by
    have hz : (⌊cutoff h⌋₊ : ℝ) ≤ exp (80*h) := Nat.floor_le (exp_pos _).le
    refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 2) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
    rw [pow_two,← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) h])
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ N*T by positivity),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg N)]

/-- This uses exactly ε = 1/100 below Z³, with arbitrary long intervals above it.
The cutoff is an integer, so the lower restriction is effective even at its boundary. -/
theorem interval_cost : ∃ K : ℝ, 0 < K ∧ ∀ {h T : ℕ} {Q A : Finset ℕ},
    1 ≤ h → firstCut h ≤ T → Pool ⌊cutoff h⌋₊ Q →
    exp (78*h) ≤ (Q.card : ℝ) →
    (∀ g ∈ A, T < g ∧ g ≤ 2*T ∧ Odd g ∧ Squarefree g ∧ Exceptional Q g) →
    (∑ g ∈ A, (g : ℝ)⁻¹) ≤ K * exp (-2*h) := by
  obtain ⟨C,hC,H⟩ := dyadic_reciprocal (1/100) (by norm_num)
  refine ⟨36*C+18,by positivity,?_⟩
  intro h T Q A hh ht hq hn ha
  have ht' : 0 < T := lt_of_lt_of_le (Nat.floor_pos.mpr
    (one_le_exp_iff.mpr (by positivity : 0 ≤ 8*(h:ℝ)))) ht
  have hz : 0 < ⌊cutoff h⌋₊ := Nat.floor_pos.mpr
    (one_le_exp_iff.mpr (by positivity))
  have hn' := (exp_pos _).trans_le hn
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr ht' : (0:ℝ) < T)
  apply le_of_mul_le_mul_right _ (pow_pos hn' 2)
  rcases le_total (T : ℝ) (exp (240*h)) with he|he
  · have hsub : A ⊆ star (2*T) := by
      intro g hg
      obtain ⟨a,b,c,d,_⟩ := ha g hg
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,c,d⟩
    have hN : exp (4*h) * exp (72*h) ≤ exp (-2*h)*Q.card := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (exp_pos _).le)
      rw [← exp_add,← exp_add]
      exact exp_le_exp.mpr (by linarith)
    refine le_trans (H ht' hz hsub hq (fun g hg => ⟨(ha g hg).1.le,(ha g hg).2.2.2.2⟩)) ?_
    calc
      _ ≤ 9*(C * exp (4*h) * (4*exp (72*h)*T) * Q.card) := by
        have h1 := mid_factor hh he
        have h2 := mid_length hh ht
        gcongr
      _ = 36*C * (exp (4*h) * exp (72*h)) * T * Q.card := by ring
      _ ≤ 36*C * (exp (-2*h)*Q.card) * T * Q.card := by gcongr
      _ = 36*C * exp (-2*h)*T*(Q.card:ℝ)^2 := by ring
      _ ≤ _ := by gcongr; linarith
  · refine le_trans (long_reciprocal ht' hq (A:=A) ?_) ?_
    · intro g hg
      obtain ⟨a,b,c,_,d⟩ := ha g hg
      exact ⟨a,b,c,d⟩
    · refine (long_cost he hn).trans ?_
      gcongr
      linarith

/-- Sum J adjacent dyadic intervals. The finite set need not contain every
admissible divisor. -/
theorem dyadic_cover {f : ℕ → ℝ} {T : ℕ} {u : ℝ} (A : Finset ℕ)
    (H : ∀ t ≥ T, ∀ B ⊆ A, (∀ g ∈ B, t < g ∧ g ≤ 2*t) → ∑ g ∈ B, f g ≤ u)
    (j : ℕ) : ∀ B ⊆ A, (∀ g ∈ B, T < g ∧ g ≤ 2^j*T) →
      ∑ g ∈ B, f g ≤ (j:ℝ)*u := by
  induction j with
  | zero =>
    intro B _ h
    have he : B = ∅ := eq_empty_iff_forall_notMem.mpr fun g hg => by
      have h' := h g hg
      simp at h'
      omega
    simp [he]
  | succ j ih =>
    intro B hab hb
    let t := 2^j*T
    have h₁ := ih (B.filter fun g => g ≤ t) (Subset.trans (filter_subset _ _) hab)
      (fun g h => ⟨(hb _ (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
    have h₂ := H t (Nat.le_mul_of_pos_left _ (by positivity)) (B.filter fun g => ¬g ≤ t)
      (Subset.trans (filter_subset _ _) hab) (by
        intro g hg
        obtain ⟨hm,ht⟩ := mem_filter.mp hg
        have hg' := (hb g hm).2
        rw [pow_succ',mul_assoc] at hg'
        exact ⟨lt_of_not_ge ht,hg'⟩)
    rw [← sum_filter_add_sum_filter_not B (fun g => g ≤ t)]
    exact (add_le_add h₁ h₂).trans (le_of_eq (by push_cast; ring))

#print axioms interval_cost
#print axioms dyadic_cover
end
end FourSelmer
