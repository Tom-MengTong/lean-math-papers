import NormValue

/-! A uniform range for all integer regions used by one application.
The sole fixed constant F may absorb the sample constant, the slope,
the shift, and the constant in the integer-quadric estimate. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
variable {X F κ : ℝ} {Q : Finset ℕ} {h j : ℕ}

structure Range (X F : ℝ) (h j : ℕ) : Prop where
  hh : 1 ≤ h
  hx : 1 ≤ X
  hf : 1 ≤ F
  tiny : 36*F ≤ cap h 1
  cost : 1+(j:ℝ) ≤ cap h 2
  high : cap h 321 ≤ √X
  logBound : log (2*X) ≤ cap h 2
  cover : X ≤ ((2^j:ℕ):ℝ)

lemma high_cap (hh : (h:ℝ)^2 ≤ log X / 1000000) (hx : 1 ≤ X) :
    cap h 321 ≤ √X := by
  apply Real.le_sqrt_of_sq_le
  rw [cap_pow]
  unfold cap
  rw [←Real.le_log_iff_exp_le (zero_lt_one.trans_le hx)]
  norm_num
  linarith [sq_nonneg (h:ℝ)]

theorem range_eventually (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hf : 1 ≤ F) :
    ∀ᶠ X : ℝ in atTop, Range X F (height κ X) (ceilingExponent κ * (height κ X)^2) := by
  let D := ceilingExponent κ
  have hD : 16/κ ≤ (D:ℝ) := Nat.le_ceil _
  filter_upwards [eventually_ge_atTop 2,
    (height_tends hk).eventually (eventually_ge_atTop D),
    (height_tends hk).eventually (eventually_ge_atTop 1),
    (height_tends hk).eventually (eventually_ge_atTop ⌈36*F⌉₊)] with X hx hd hh hz
  let h := height κ X
  have x1 : 1 ≤ X := le_trans (by norm_num) hx
  have x0 := zero_lt_one.trans_le x1
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have he : (h:ℝ) ≤ h^2 := by nlinarith
  have dd : D ≤ h^2 := hd.trans (Nat.le_self_pow (by decide) _)
  have dc := harmonic_cap hh dd
  have hh0 : (h:ℝ)^2 ≤ log X / 1000000 := by
    have h0 := (height_bounds hk x1 hh).1
    norm_num at hu
    linarith [mul_le_mul_of_nonneg_right hu (log_nonneg x1)]
  have hh1 := (height_bounds hk x1 hh).2
  refine ⟨hh,x1,hf,?_,dc,high_cap hh0 x1,?_,?_⟩
  · have h2 : 36*F ≤ (h:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hz)
    unfold cap
    linarith [add_one_le_exp (1*(h:ℝ)^2)]
  · have h2 : (2:ℝ)*(4/κ) ≤ D := by
      rw [←mul_div_assoc]
      exact (div_le_div_of_nonneg_right (by norm_num) hk.le).trans hD
    apply le_trans _ dc
    push_cast
    rw [log_mul (by norm_num) x0.ne']
    have he := mul_le_mul_of_nonneg_right h2 (sq_nonneg (h:ℝ))
    rw [mul_assoc] at he
    have h3 := (mul_le_mul_of_nonneg_left hh1 (by norm_num : (0:ℝ) ≤ 2)).trans he
    linarith [log_le_log (by norm_num) hx]
  · have hY : (⌈X⌉₊:ℝ) ≤ X^2 := by
      nlinarith [Nat.ceil_lt_add_one x0.le]
    have hv := (fits_range hk hu x1 hh (Nat.le_ceil X) hY).2
    exact (Nat.le_ceil X).trans (Nat.cast_le.mpr hv)

#print axioms range_eventually
end
end FourSelmer.NormGrid
