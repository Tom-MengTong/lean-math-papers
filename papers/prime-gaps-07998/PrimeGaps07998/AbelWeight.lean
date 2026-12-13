import PrimeGaps07998.Kusmin

/-! Exact Abel summation for complex amplitudes at both end points. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Finset

def mass (w : ℤ → ℂ) (a b : ℤ) := ‖w b‖ + ∑ n ∈ Ico a b, ‖w n - w (n+1)‖
def weighted (w : ℤ → ℂ) (f : ℤ → ℝ) (a b : ℤ) :=
  ∑ n ∈ Icc a b, w n * e (f n)

theorem abel_exact (w : ℤ → ℂ) (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    weighted w f a b = w b * segment f a b +
      ∑ n ∈ Ico a b, (w n - w (n+1)) * segment f a n := by
  induction b, hab using Int.leInduction with
  | base => simp [weighted,segment]
  | succ b hab ih =>
    have h1 : Icc a (b+1) = insert (b+1) (Icc a b) := by
      ext z; simp only [mem_Icc,mem_insert];omega
    have h2 : Ico a (b+1) = insert b (Ico a b) := by
      ext z; simp only [mem_Ico,mem_insert];omega
    have h3 : weighted w f a (b+1) = w (b+1) * e (f (b+1)) + weighted w f a b := by
      rw [weighted,h1,sum_insert (by simp)];rfl
    rw [h3,ih,segment_extend f hab,h2,sum_insert (by simp)]
    ring

theorem weighted_bound (w : ℤ → ℂ) (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) {R : ℝ}
    (h : ∀ k ∈ Icc a b, ‖segment f a k‖ ≤ R) :
    ‖weighted w f a b‖ ≤ mass w a b * R := by
  rw [abel_exact w f hab,mass,add_mul,sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h b (right_mem_Icc.mpr hab)) (norm_nonneg _)
  · refine sum_le_sum fun k hk => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h k (Ico_subset_Icc_self hk)) (norm_nonneg _)

theorem pointwise_mass (w : ℤ → ℂ) {a b n : ℤ} (hn : n ∈ Icc a b) :
    ‖w n‖ ≤ mass w a b := by
  obtain ⟨han,hnb⟩ := mem_Icc.mp hn
  clear hn
  induction b, hnb using Int.leInduction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ b hnb ih =>
    have h2 : Ico a (b+1) = insert b (Ico a b) := by
      ext z; simp only [mem_Ico,mem_insert];omega
    rw [mass,h2,sum_insert (by simp)]
    unfold mass at ih
    linarith only [ih,norm_sub_norm_le (w b) (w (b+1))]

theorem mass_nonneg (w : ℤ → ℂ) (a b : ℤ) : 0 ≤ mass w a b := by
  unfold mass;positivity

theorem mass_mul (w v : ℤ → ℂ) (a b : ℤ) :
    mass (fun n => w n * v n) a b ≤ 2 * mass w a b * mass v a b := by
  have he : (∑ n ∈ Ico a b, ‖w n * v n - w (n+1) * v (n+1)‖) ≤
      mass w a b * (∑ n ∈ Ico a b, ‖v n - v (n+1)‖) +
      (∑ n ∈ Ico a b, ‖w n - w (n+1)‖) * mass v a b := by
    rw [mul_sum,sum_mul,← sum_add_distrib]
    refine sum_le_sum ?_
    intro n hn
    have h' := mem_Ico.mp hn
    rw [show w n*v n - w (n+1)*v (n+1) =
      w n*(v n-v (n+1)) + (w n-w (n+1))*v (n+1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (pointwise_mass w (Ico_subset_Icc_self hn)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (pointwise_mass v (mem_Icc.mpr ⟨by omega,by omega⟩)) (norm_nonneg _))
  rw [mass,norm_mul]
  refine (add_le_add_right he _).trans ?_
  unfold mass
  have hp : 0 ≤ ‖w b‖ * ‖v b‖ := by positivity
  have hq : 0 ≤ ‖w b‖ * (∑ n ∈ Ico a b, ‖v n-v (n+1)‖) := by positivity
  have hr : 0 ≤ (∑ n ∈ Ico a b, ‖w n-w (n+1)‖) * ‖v b‖ := by positivity
  linarith only [hp,hq,hr]

end PrimeGaps.Osc
