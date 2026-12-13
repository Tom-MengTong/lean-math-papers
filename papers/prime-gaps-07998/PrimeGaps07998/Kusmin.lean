import PrimeGaps07998.KusminKernel
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-! Discrete first derivative test on an arbitrary integer interval.
The integer k is fixed on this interval. The proof tracks both endpoints. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Finset

def step (f : ℤ → ℝ) (k n : ℤ) := f (n+1) - f n - k
def segment (f : ℤ → ℝ) (a b : ℤ) := ∑ n ∈ Icc a b, e (f n)

theorem step_id (f : ℤ → ℝ) (k n : ℤ) (hl : 0 < step f k n) (hu : step f k n < 1) :
    e (f n) = (e (f (n+1)) - e (f n)) * kernel (step f k n) := by
  have h : e (f (n+1)) = e (f n) * e (step f k n) := by
    rw [step,e_period,← e_add,add_sub_cancel]
  conv_rhs => rw [h,← mul_sub_one, mul_assoc, kernel_mul hl hu,mul_one]

theorem segment_extend (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    segment f a (b+1) = e (f (b+1)) + segment f a b := by
  have he : Icc a (b+1) = insert (b+1) (Icc a b) := by
    ext n
    simp only [mem_Icc,mem_insert]
    omega
  rw [segment,segment,he,sum_insert]
  simp

theorem walk (f : ℤ → ℝ) (k : ℤ) {a b : ℤ} (hab : a ≤ b)
    (hb : ∀ n ∈ Icc a b, 0 < step f k n ∧ step f k n < 1)
    (hm : ∀ n ∈ Ico a b, step f k n ≤ step f k (n+1)) :
    ‖segment f a b - e (f (b+1)) * kernel (step f k b) + e (f a) * kernel (step f k a)‖ ≤
      v (step f k b) - v (step f k a) := by
  induction b, hab using Int.leInduction with
  | base =>
    obtain ⟨hl,hu⟩ := hb a (by simp)
    rw [segment,Icc_self,sum_singleton]
    have hs := step_id f k a hl hu
    rw [show e (f a) - e (f (a+1)) * kernel (step f k a) + e (f a) * kernel (step f k a) =
      0 by linear_combination hs, norm_zero,sub_self]
  | succ b hab ih =>
    have hsub : Icc a b ⊆ Icc a (b+1) := Icc_subset_Icc_right (by omega)
    have hi := ih (fun n hn => hb n (hsub hn))
      (fun n hn => hm n (Ico_subset_Ico_right (show b ≤ b+1 by omega) hn))
    have hp := hb (b+1) (right_mem_Icc.mpr (by omega))
    have hc := hb b (mem_Icc.mpr ⟨hab,by omega⟩)
    have he := hm b (mem_Ico.mpr ⟨hab,by omega⟩)
    have hv := v_incr hc.1 hp.2 he
    have hs := step_id f k (b+1) hp.1 hp.2
    rw [segment_extend f hab]
    let E := segment f a b - e (f (b+1)) * kernel (step f k b) + e (f a) * kernel (step f k a)
    let J := e (f (b+1)) * (kernel (step f k b) - kernel (step f k (b+1)))
    have hj : ‖J‖ = v (step f k (b+1)) - v (step f k b) := by
      unfold J
      rw [norm_mul,norm_e,one_mul,norm_sub_rev,kernel_change,
        abs_of_nonneg (sub_nonneg.mpr hv)]
    calc
      _ = ‖E+J‖ := by
        congr 1
        unfold E J
        linear_combination hs
      _ ≤ ‖E‖+‖J‖ := norm_add_le _ _
      _ ≤ _ := by rw [hj]; unfold E; linarith only [hi]

theorem kusmin (f : ℤ → ℝ) (k : ℤ) {a b : ℤ} {δ : ℝ} (hd : 0 < δ)
    (hb : ∀ n ∈ Icc a b, δ ≤ step f k n ∧ step f k n ≤ 1-δ)
    (hm : ∀ n ∈ Ico a b, step f k n ≤ step f k (n+1)) :
    ‖segment f a b‖ ≤ 6/δ := by
  by_cases hab : a ≤ b
  · have hh := walk f k hab
      (fun n hn => ⟨hd.trans_le (hb n hn).1,by linarith [(hb n hn).2]⟩) hm
    have ha := hb a (left_mem_Icc.mpr hab)
    have hb' := hb b (right_mem_Icc.mpr hab)
    have hp (n : ℤ) (hn : n ∈ Icc a b) (j : ℤ) :
        ‖e (f j) * kernel (step f k n)‖ ≤ 2/δ := by
      rw [norm_mul,norm_e,one_mul]; exact kernel_le hd (hb n hn).1 (hb n hn).2
    let J := e (f (b+1)) * kernel (step f k b)
    let A := e (f a) * kernel (step f k a)
    have hx : ‖J‖ ≤ 2/δ := hp _ (right_mem_Icc.mpr hab) _
    have hy : ‖A‖ ≤ 2/δ := hp _ (left_mem_Icc.mpr hab) _
    have hv : v (step f k b) - v (step f k a) ≤ 1/δ+1/δ := by
      linarith [(abs_le.mp (v_le hd ha.1 ha.2)).1, (abs_le.mp (v_le hd hb'.1 hb'.2)).2]
    change ‖segment f a b - J + A‖ ≤ _ at hh
    have h₁ := norm_sub_le (segment f a b - J + A) A
    have h₂ := norm_add_le (segment f a b - J) J
    rw [add_sub_cancel_right] at h₁
    rw [sub_add_cancel] at h₂
    linarith only [h₁,h₂,hx,hy,hh,hv,show 6/δ=(2/δ+2/δ)+(1/δ+1/δ) by ring]
  · rw [segment,Icc_eq_empty_of_lt (not_le.mp hab),sum_empty,norm_zero]
    positivity

end PrimeGaps.Osc
