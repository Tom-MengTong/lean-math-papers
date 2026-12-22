import NGScale

/-! The moving window and a lower bound uniform in the target order. -/
open Real Filter FourSelmer.Signs
noncomputable section
namespace FourSelmer.Gaussian

def coeff (A : ℝ) := 1+A^2+A^4

def index (A : ℝ) := ⌈A^2⌉₊ + 1

lemma coeff_pos (A : ℝ) : 0 < coeff A := by unfold coeff; positivity

variable {h k : ℕ} {A x : ℝ}

theorem density_lower (H : Large h) (hx : |x-2*h| ≤ A*radius h) :
    1/(h:ℝ)^index A ≤ density h x := by
  have hp := H.hp
  have hl := H.lp
  have sh : √(2*π*h) ≤ (h:ℝ) :=
    (sqrt_le_left hp.le).mpr (by simpa [sq] using mul_le_mul_of_nonneg_right H.pi_le hp.le)
  have v : (x-2*h)^2 ≤ (A^2) * ((h:ℝ)*log h) := by
    have e := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rwa [sq_abs,mul_pow,H.sq] at e
  have z : ((h:ℝ)^⌈A^2⌉₊)⁻¹ ≤ exp (-((x-2*h)^2)/(2*h)) := by
    rw [←exp_log (by positivity : 0 < (h:ℝ)^⌈A^2⌉₊),log_pow,←exp_neg,exp_le_exp,
      neg_div,neg_le_neg_iff,div_le_iff₀ (by positivity)]
    have a : A^2 ≤ 2*(⌈A^2⌉₊:ℝ) := by linarith [Nat.le_ceil (A^2),sq_nonneg A]
    exact v.trans ((mul_le_mul_of_nonneg_right a
      (mul_nonneg hp.le (by linarith : 0 ≤ log h))).trans_eq (by ring))
  rw [density,index,pow_succ,one_div,mul_inv_rev]
  exact mul_le_mul (by gcongr) z (by positivity) (by positivity)

theorem band_log (H : Large h) (hk : |(k:ℝ)-2*h| ≤ A*radius h) (ha : A*radius h ≤ h) :
    |deviation h k| ≤ coeff A * (log h)^2 / h := by
  have hp := H.hp
  have hl : log h ≤ (log h)^2 := by nlinarith [H.lp]
  refine (band_bound H.pos hk ha).trans ?_
  rw [mul_pow,mul_pow,show radius h^4 = ((h:ℝ)*log h)^2 by rw [←H.sq];ring,H.sq]
  calc
    _ = (1 + A^2*log h + A^4*(log h)^2)/h := by field_simp
    _ ≤ _ := by
      rw [coeff]
      refine div_le_div_of_nonneg_right ?_ hp.le
      linarith [H.l2,mul_le_mul_of_nonneg_left hl (sq_nonneg A)]

lemma band_error (H : Large h) (A : ℝ) :
    coeff A * (log h)^2 / h ≤ coeff A * scale h := by
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H.wide H.hp.le) (coeff_pos A).le

theorem band (H : Large h) (hk : |(k:ℝ)-2*h| ≤ A*radius h)
    (ha : A*radius h ≤ h) (hc : coeff A * scale h ≤ 1) :
    |prob (4*h) k - density h k| ≤ 2*(coeff A*scale h)*density h k := by
  have z : k ≤ 4*h := by
    have : (k:ℝ) ≤ 4*h := by linarith [(abs_le.mp hk).2,H.hp]
    exact_mod_cast this
  exact abs_ratio (prob_pos z) (density_pos H.pos _) hc
    ((band_log H hk ha).trans (band_error H A))

#print axioms density_lower
#print axioms band_log
#print axioms band
end FourSelmer.Gaussian
