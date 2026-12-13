import PrimeGaps07998.MassQuadrature
import PrimeGaps07998.Cross

/-! Finite masks for the original columns. A link records its prime as
well as the lower index. The product cutoff remains in the target set. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical

def flag (S : Finset ℕ) : Column := fun k => if k ∈ S then 1 else 0

def arrivals (K : ℕ) (S : Finset ℕ) (k : ℕ) :=
  (low K).filter fun p => ¬p ∣ k ∧ k*p ∈ S

def incoming (K : ℕ) (L : ℝ) (S : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ p ∈ arrivals K S k, primeWeight L p

def tilt (L : ℝ) (k : ℕ) := 1 - β + scale L k

variable {K k : ℕ} {S T : Finset ℕ} {L t : ℝ}

theorem tilt_pos (hl : 0 < L) (k : ℕ) : 0 ≤ tilt L k :=
  add_nonneg (by norm_num [β]) (div_nonneg (Real.log_natCast_nonneg _) hl.le)

theorem tilt_le_one (hl : 0 < L) (hk : k ∈ ids (cutoff L H)) : tilt L k ≤ 1 := by
  have h := (le_cutoff hl (mem_Icc.mp hk).1).mp (mem_Icc.mp hk).2
  unfold tilt
  norm_num [β,H] at *
  linarith

theorem flag_small (K : ℕ) (S : Finset ℕ) : Small K (flag S) := by
  intro k _
  unfold flag
  split <;> norm_num

theorem flag_whole (hs : S ⊆ ids K) (L : ℝ) : R K L (flag S) = whole S L := by
  funext d
  unfold R whole sieve flag
  conv_rhs => rw [← inter_eq_right.mpr hs, ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split <;> simp

theorem flag_lift (hs : S ⊆ ids K) (k p : ℕ) :
    liftPrime K p (flag S) k = if ¬p ∣ k ∧ k*p ∈ S then 1 else 0 := by
  by_cases hu : k*p ∈ S
  · have hk := (mem_Icc.mp (hs hu)).2
    by_cases hd : p ∣ k <;> simp [liftPrime,flag,hd,hu,hk]
  · simp [liftPrime,flag,hu]

theorem incoming_eq (hs : S ⊆ ids K) (L : ℝ) (k : ℕ) :
    incoming K L S k = ∑ p ∈ low K, primeWeight L p * liftPrime K p (flag S) k := by
  simp only [incoming,arrivals,sum_filter,flag_lift hs,mul_ite,mul_one,mul_zero]

theorem flag_row (hs : S ⊆ ids K) (ht : T ⊆ ids K) (L t : ℝ) (k : ℕ) :
    row K L t (flag S) (flag T) k =
      (t-scale L k) * flag S k * flag T k +
        (flag S k * incoming K L T k + flag T k * incoming K L S k) := by
  rw [row,incoming_eq ht,incoming_eq hs,mul_sum,mul_sum,← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun p _ => by unfold arc; ring)

theorem square_main (hs : S ⊆ ids K) (L : ℝ) :
    qMain K L β (flag S) (flag S) =
      ∑ k ∈ S, mass L k * tilt L k * (β - scale L k + 2 * incoming K L S k) := by
  rw [qMain]
  conv_rhs =>
    lhs; rw [← inter_eq_right.mpr hs, ← filter_mem_eq_inter]
  rw [sum_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [flag_row hs hs]
  by_cases h : k ∈ S <;> simp only [tilt,flag,h,ite_false,ite_true] <;> ring

theorem incoming_upper (hl : 0 < L) (ht : 0 ≤ t)
    (hi : ∀ p ∈ arrivals K S k, scale L p ≤ t) :
    incoming K L S k ≤ t + 42/L :=
  supported_prime_upper hl ht ((base_primes _).sub (filter_subset _ _)) hi

theorem diag_mask_bound (hL : 10^9 ≤ L) (hs : S ⊆ ids (cutoff L H))
    {F : ℕ → ℝ} (hi : ∀ k ∈ S, incoming (cutoff L H) L S k ≤ F k + 42/L) :
    qMain (cutoff L H) L β (flag S) (flag S) ≤
      (∑ k ∈ S, mass L k * tilt L k * (β - scale L k + 2 * F k)) + 84/L := by
  have hl : 0 < L := by linarith
  have hh : massSum S L * (84/L) ≤ 84/L :=
    mul_le_of_le_one_left (by positivity) (massSum_le_one hL hs)
  rw [square_main hs]
  refine le_trans ?_ (add_le_add_right hh _)
  rw [massSum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hm := mass_nonneg hl.le k
  have h := mul_le_mul_of_nonneg_left (hi _ hk) (mul_nonneg hm (tilt_pos hl k))
  have he := mul_le_mul_of_nonneg_left (tilt_le_one hl (hs hk)) (mul_nonneg hm
    (show 0 ≤ (42:ℝ)/L by positivity))
  rw [show (84:ℝ)/L = 2 * (42/L) by ring]
  linarith only [h,he]

theorem mask_cost (hL : 100 ≤ L) (hs : S ⊆ ids (cutoff L H))
    (ht : T ⊆ ids (cutoff L H)) :
    |cost (cutoff L β) L (whole S L) (whole T L) -
      qMain (cutoff L H) L β (flag S) (flag T)| ≤ errQ L := by
  rw [← flag_whole hs,← flag_whole ht]
  exact at_beta hL (flag_small _ _) (flag_small _ _)

end PrimeGaps.Pair
