import OtherRows

/-! Relate the integer-scale estimates to the real parameter X with
h = floor (sqrt (κ log X)). -/

open Real Filter
namespace FourSelmer
noncomputable section

def height (κ X : ℝ) := ⌊√(κ * log X)⌋₊

theorem height_tends {κ : ℝ} (hk : 0 < κ) : Tendsto (height κ) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (exp ((b:ℝ)^2 / κ))] with X hx
  have h₁ := (Real.le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx
  have h₂ : (b:ℝ)^2 ≤ κ * log X := by
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp h₁
  exact Nat.le_floor (Real.le_sqrt_of_sq_le h₂)

theorem height_bounds {κ X : ℝ} (hk : 0 < κ) (hx : 1 ≤ X) (hh : 1 ≤ height κ X) :
    (height κ X : ℝ)^2 ≤ κ*log X ∧ log X ≤ (4/κ)*(height κ X:ℝ)^2 := by
  let h := height κ X
  have hx' : 0 ≤ κ*log X := mul_nonneg hk.le (log_nonneg hx)
  have hl : (h:ℝ) ≤ √(κ*log X) := Nat.floor_le (sqrt_nonneg _)
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hu : √(κ*log X) ≤ 2*(h:ℝ) := by
    have h₁ : √(κ*log X) < (h:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨(pow_le_pow_left₀ (Nat.cast_nonneg h) hl 2).trans_eq (Real.sq_sqrt hx'),?_⟩
  have h₂ := pow_le_pow_left₀ (sqrt_nonneg _) hu 2
  rw [Real.sq_sqrt hx'] at h₂
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  change log X * κ ≤ 4*(h:ℝ)^2
  linarith

/-- D is fixed once κ is fixed. -/
def ceilingExponent (κ : ℝ) : ℕ := ⌈16/κ⌉₊

theorem fits_range {κ X : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hx : 1 ≤ X)
    (hh : 1 ≤ height κ X) {Y : ℕ} (hlo : X ≤ Y) (hhi : (Y:ℝ) ≤ X^2) :
    let h := height κ X
    ((cutoff h)^(2*h))^2 ≤ (Y:ℝ) ∧ Y ≤ 2^(ceilingExponent κ * h^2) := by
  let h := height κ X
  let D := ceilingExponent κ
  obtain ⟨a,b⟩ := height_bounds hk hx hh
  have a' : (h:ℝ)^2 ≤ κ * log X := a
  have b' : log X ≤ (4/κ)*(h:ℝ)^2 := b
  have hx' : 0 < X := lt_of_lt_of_le zero_lt_one hx
  have hu' : 320*κ ≤ 1 := by norm_num at hu; linarith
  constructor
  · have he : ((cutoff h)^(2*h))^2 = exp (320*(h:ℝ)^2) := by
      unfold cutoff
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine le_trans (le_of_eq he) (le_trans ?_ hlo)
    apply (Real.le_log_iff_exp_le hx').mp
    linarith [mul_le_mul_of_nonneg_right hu' (Real.log_nonneg hx)]
  · apply (Nat.cast_le (α:=ℝ)).mp
    refine le_trans hhi ?_
    change X^2 ≤ ((2^(D*h^2):ℕ):ℝ)
    push_cast
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    have hD : 16/κ ≤ (D:ℝ) := Nat.le_ceil _
    have hK : 2 * (4/κ) ≤ (D:ℝ)*log 2 := by
      have h₂ := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) D)
      calc
        _ = (16/κ)*(1/2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hD (by norm_num : (0:ℝ) ≤ 1/2)).trans h₂
    linarith [mul_le_mul_of_nonneg_right hK (sq_nonneg (h:ℝ))]

#print axioms height_tends
#print axioms fits_range
end
end FourSelmer
