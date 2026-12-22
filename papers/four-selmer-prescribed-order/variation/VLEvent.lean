import VLVariation

/-! For any choice of events, the discrepancy has the factor one half
in the usual total variation convention. Primes outside the retained
set have mass zero on both sides. -/
noncomputable section
open Finset FourSelmer.Replace FourSelmer.Sample FourSelmer.NormGrid
open scoped Classical
namespace FourSelmer.Chart.Observe
variable {n : ℕ} {G : List ℕ → Finset ℕ} {D : Data n}
  {t : ℕ → ℕ} {l k : ℤ} {m : List ℕ} {c : ℕ → ℂ} {P Q : Finset ℕ} {E : ℝ}

theorem zero_total :
    ∑ o ∈ outcomes l k m G D t, deviation G D t l k c m o = 0 := by
  have h := expand_cells (G:=G) (D:=D) (t:=t) (l:=l) (k:=k) (m:=m)
    (fun _ _ _ _ _ _ => 1) c
  simp only [unpack,one_mul] at h
  rw [h]
  refine sum_eq_zero fun p _ => ?_
  rw [← recover]
  change c p * (1 - mean (fun _ : Tape n => 1)) = 0
  rw [mean_const,sub_self,mul_zero]

theorem event_bound (e : Outcome n → Prop) :
    2 * ‖∑ o ∈ (outcomes l k m G D t).filter e, deviation G D t l k c m o‖ ≤
    sumNorm G D t l k c m := by
  let S := outcomes l k m G D t
  let a := deviation G D t l k c m
  have h : (∑ o ∈ S.filter e, a o) + (∑ o ∈ S.filter (fun o => ¬ e o), a o) = 0 := by
    rw [sum_filter_add_sum_filter_not]
    exact zero_total
  have g := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg] at g
  rw [two_mul,sumNorm,← sum_filter_add_sum_filter_not S e]
  exact add_le_add (norm_sum_le _ _) (g.le.trans (norm_sum_le _ _))

theorem events (h : variation P Q l k G D t E) (c : ℕ → ℂ) (b : ∀ p ∈ P, ‖c p‖ ≤ 1)
    (e : Outcome n → Prop) :
    (∑ m ∈ tuples n Q,
      ‖∑ o ∈ (outcomes l k m G D t).filter e, deviation G D t l k c m o‖) /
      (count n Q * (P.card:ℝ)) ≤ E/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← mul_div_assoc,mul_sum]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun m _ => event_bound e))
    (by unfold count; positivity)).trans (h c b)

#print axioms events
end FourSelmer.Chart.Observe
