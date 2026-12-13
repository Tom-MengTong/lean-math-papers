import PrimeGaps07998.PotentialPoly

/-! Attach a common inverse-seventh-power tail. The positivity identities
on the last unit interval use only x ≥ 0 and 1-x ≥ 0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace PrimeGaps.Envelope

theorem A4_tail {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    A4 x * (6-x)^8 ≤ (5-x)*(21875/2) := by
  have ht := sub_nonneg.mpr hy
  rw [← sub_nonneg]
  convert (show (0:ℝ) ≤ ((1-x)^2 * (
    2109518000 + 3133124208*x^1 + 2676615472*x^2 + 2439141104*x^3 + 3095243184*x^4 +
    3179143984*x^5 + 3421332752*x^6 + 3638922096*x^7 + 3856206800*x^8 +
    4079119722*x^9 + 4297665561*x^10 + 4517940465*x^11 + 4737807647*x^12 +
    4957734636*x^13 + 5177656244*x^14 ) +
    5397578125*(1-x)*x^15 + 219921875*x^16)/100000 by positivity) using 1
  unfold A4
  ring

theorem B4_tail {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    B4 x * (6-x)^8 ≤ (5-x)*(21875/2) := by
  have ht := sub_nonneg.mpr hy
  rw [← sub_nonneg]
  convert (show (0:ℝ) ≤ ((1-x)^2 * (
    2109518000 + 3136483440*x^1 + 2957671216*x^2 + 3161189360*x^3 + 3418351536*x^4 +
    3642961648*x^5 + 3861051728*x^6 + 4081232496*x^7 + 4268924240*x^8 +
    4508782364*x^9 + 4714415507*x^10 + 4932431392*x^11 + 5147704293*x^12 +
    5363360940*x^13 + 5578984340*x^14 ) +
    5794609375*(1-x)*x^15 + 215625000*x^16)/100000 by positivity) using 1
  unfold B4
  ring

def T (s : ℝ) := (3125/2)/s^7
def sT (s : ℝ) := (21875/2)/s^8

theorem T_nn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ T s := by unfold T; positivity
theorem sT_nn {s : ℝ} (_hs : 0 ≤ s) : 0 ≤ sT s := by unfold sT; positivity

theorem T_step {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b-a)*sT b ≤ T a-T b := by
  have hb := ha.trans_le hab
  have h := power_lower ha.le hab 6
  norm_num at h
  have u := mul_le_mul_of_nonneg_left h hb.le
  have v := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (b-a)*a^6)
  unfold sT T
  field_simp
  linarith only [u,v]

theorem T_tail {b : ℝ} (hb : 6 ≤ b) : T (b-1) ≤ (b-1)*sT b := by
  have hp : 0 < b-1 := by linarith
  have hq : 0 < b := by linarith
  have h : 5*b ≤ 6*(b-1) := by linarith
  have u := pow_le_pow_left₀ (by positivity) h 8
  have v := pow_nonneg hp.le 8
  unfold T sT
  field_simp
  linarith only [u,v]

theorem near_cut : B2 (3-(cutoff-1)) ≤ cutoff-1 := by norm_num [B2,cutoff]
theorem near_slope {x : ℝ} (hx : 4-cutoff ≤ x) : 1 ≤ sA3 x := by
  have hp : 0 ≤ 4-cutoff := by norm_num [cutoff]
  have hn : 0 ≤ x := hp.trans hx
  have h : 1 ≤ sA3 (4-cutoff) := by norm_num [sA3,cutoff]
  refine h.trans ?_
  unfold sA3
  gcongr

end PrimeGaps.Envelope
