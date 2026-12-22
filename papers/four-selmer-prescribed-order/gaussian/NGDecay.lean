import Mathlib.Analysis.Complex.ExponentialBounds
import NGRange

/-! Uniform errors smaller than any prescribed inverse power of h. -/
open Real Filter FourSelmer.Flip
noncomputable section
namespace FourSelmer.Gaussian

def saving (h n : ℕ) := 1/(h:ℝ)^n
def tailExp (h : ℕ) := (cutoff h).choose 2 - cutoff h

lemma saving_pos {h : ℕ} (hh : 0 < h) (n : ℕ) : 0 < saving h n := by
  unfold saving; positivity

lemma saving_succ {h : ℕ} (hh : 0 < h) (n : ℕ) :
    saving h (n+1)*h = saving h n := by
  rw [saving,saving,pow_succ];field_simp

lemma saving_down {h a b : ℕ} (hh : 0 < h) (he : a ≤ b) :
    saving h b ≤ saving h a := by
  apply one_div_le_one_div_of_le (by positivity : 0 < (h:ℝ)^a)
  exact pow_le_pow_right₀ (by exact_mod_cast hh : (1:ℝ) ≤ h) he

lemma dyadic {h k n : ℕ} (hh : 0 < h) (he : 2*n*log h ≤ (k:ℝ)) :
    ((2:ℝ)⁻¹)^k ≤ saving h n := by
  rw [inv_pow,saving,one_div]
  have e : (h:ℝ)^n ≤ 2^k := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k),
      Nat.cast_nonneg (α:=ℝ) k]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) e

lemma tailExp_ge (n : ℕ) :
    ∀ᶠ h : ℕ in atTop, 2*n*log h ≤ (tailExp h:ℝ) := by
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,t.eventually (eventually_ge_atTop (10+8*(n:ℝ)))] with h H e
  change 10+8*(n:ℝ) ≤ log h at e
  have l := Nat.lt_floor_add_one (log h)
  change log h < (cutoff h:ℝ)+1 at l
  have j : cutoff h ≤ (cutoff h).choose 2 := by
    rw [Nat.choose_two_right]
    have d : 2 ≤ cutoff h-1 := by have := H.cut.1;omega
    have := Nat.mul_le_mul_left (cutoff h) d
    omega
  rw [tailExp,Nat.cast_sub j,Nat.cast_choose_two]
  have g := H.cut.2.1
  have hh : 0 ≤ (cutoff h:ℝ) := by positivity
  have hn : 0 ≤ (n:ℝ) := by positivity
  have b : 8*n+8 ≤ (cutoff h:ℝ) := by linarith
  linarith [mul_le_mul_of_nonneg_left b hh,
    mul_le_mul_of_nonneg_left l.le hn,mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ cutoff h by linarith) hn]

lemma rapid (n : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, tailExp h ≤ j ∨ h ≤ j →
      ((2:ℝ)⁻¹)^j ≤ saving h n := by
  filter_upwards [large,tailExp_ge n,
    log_bound 2 one_pos] with h H e f j d
  apply dyadic H.pos
  rcases d with d|d
  · exact e.trans (by exact_mod_cast d)
  rw [one_mul] at f
  have a : (cutoff h:ℝ) ≤ log h := H.cut.2.1
  have b : ((tailExp h):ℝ) ≤ h := by
    refine (Nat.cast_le.mpr (Nat.sub_le _ _) : (tailExp h:ℝ) ≤
      ((cutoff h).choose 2:ℝ)).trans ?_
    rw [Nat.cast_choose_two]
    have i : √(h:ℝ) ≤ h := (sqrt_le_left H.hp.le).mpr (by nlinarith [show (1:ℝ) ≤ h by exact_mod_cast H.pos])
    linarith [f.trans i,pow_le_pow_left₀ (by positivity) a 2,Nat.cast_nonneg (α:=ℝ) (cutoff h)]
  exact e.trans (b.trans (by exact_mod_cast d))

#print axioms rapid
end FourSelmer.Gaussian
