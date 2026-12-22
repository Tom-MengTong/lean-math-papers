import NGRelative
open Real Filter Topology
noncomputable section
namespace FourSelmer.Gaussian

def radius (h : ℕ) := √((h:ℝ)*log h)
def scale (h : ℕ) := radius h / h
def rate (h : ℕ) := (log h)^2 * scale h

structure Large (h : ℕ) : Prop where
  pos : 0 < h
  pi_le : 2*π ≤ h
  log_ge : 4 ≤ log h
  wide : (log h)^2 ≤ radius h

lemma log_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℕ in atTop, (log h)^n ≤ δ * √h := by
  have e := (isLittleO_log_rpow_rpow_atTop (s:=1/2) (n:ℝ) (by norm_num)).bound hδ
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually e] with h t
  rw [rpow_natCast,norm_eq_abs,norm_eq_abs,←sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg _)] at t
  exact (le_abs_self _).trans t

lemma large : ∀ᶠ h : ℕ in atTop, Large h := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_gt_atTop (0:ℕ), t.eventually (eventually_ge_atTop (2*π)),
    (tendsto_log_atTop.comp t).eventually (eventually_ge_atTop (4:ℝ)),
    log_bound 2 one_pos] with h hh hp hl e
  change 4 ≤ log h at hl
  rw [one_mul] at e
  exact ⟨hh,hp,hl,e.trans (sqrt_le_sqrt (by nlinarith [show (0:ℝ) ≤ h by positivity] :
    (h:ℝ) ≤ h*log h))⟩

namespace Large
variable {h : ℕ} (H : Large h)
include H

lemma hp : 0 < (h:ℝ) := by exact_mod_cast H.pos
lemma lp : 1 ≤ log h := by linarith [H.log_ge]
lemma l2 : 1 ≤ (log h)^2 := one_le_pow₀ H.lp
lemma root : 1 ≤ radius h := H.l2.trans H.wide
lemma rp : 0 < radius h := by linarith [H.root]
lemma sp : 0 < scale h := div_pos H.rp H.hp
lemma sq : radius h ^ 2 = h * log h :=
  sq_sqrt (mul_nonneg H.hp.le (by linarith [H.lp]))
lemma sc : scale h ≤ rate h := le_mul_of_one_le_left H.sp.le H.l2
lemma inv : 1/(h:ℝ) ≤ scale h := div_le_div_of_nonneg_right H.root H.hp.le
lemma rp_bound : radius h ≤ √h * log h := by
  have l := H.lp
  have e : (h:ℝ)*log h ≤ h*(log h)^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) H.hp.le
  unfold radius
  apply (sqrt_le_sqrt e).trans_eq
  rw [sqrt_mul H.hp.le,sqrt_sq (by linarith : 0 ≤ log h)]

end Large

theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [large] with h H
    exact ha.trans_le (H.sp.le.trans H.sc)
  filter_upwards [large,log_bound 3 (half_pos ha)] with h H e
  refine lt_of_le_of_lt ?_ (half_lt_self ha)
  rw [rate,scale,←mul_div_assoc,div_le_iff₀ H.hp]
  calc
    _ ≤ log h^2 * (√h * log h) :=
      mul_le_mul_of_nonneg_left H.rp_bound (sq_nonneg _)
    _ = log h^3 * √h := by ring
    _ ≤ a/2 * √h * √h := mul_le_mul_of_nonneg_right e (sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, ←sq, sq_sqrt H.hp.le]

theorem rate_small (C : ℝ) : ∀ᶠ h : ℕ in atTop, C * rate h ≤ 1 := by
  have t := rate_zero.const_mul C
  rw [mul_zero] at t
  exact t.eventually (ge_mem_nhds zero_lt_one)

#print axioms large
#print axioms rate_zero
end FourSelmer.Gaussian
