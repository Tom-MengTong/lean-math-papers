import NGTelescope

/-! A two-sided relative approximation usable at moving order slices. -/
open Real FourSelmer.Signs
noncomputable section
namespace FourSelmer.Gaussian

theorem dev_negative {h j : ℕ} (hj : j ≤ h) :
    deviation h (2*h-j) = deviation h (2*h+j) := by
  have e := Nat.choose_symm (show 2*h+j ≤ 4*h by omega)
  rw [show 4*h-(2*h+j)=2*h-j by omega] at e
  rw [deviation,deviation,prob,prob,e,density,density,
    Nat.cast_sub (by omega : j ≤ 2*h)]
  push_cast
  rw [show (2*(h:ℝ)-j-2*h)^2 = (2*h+j-2*h:ℝ)^2 by ring]

theorem band_bound {h k : ℕ} {d : ℝ} (hh : 0 < h)
    (hk : |(k:ℝ)-2*h| ≤ d) (hd : d ≤ h) :
    |deviation h k| ≤ 1/(h:ℝ) + d^2/h^2 + d^4/h^3 := by
  obtain ⟨j,hj,e,w⟩ : ∃ j : ℕ, j ≤ h ∧ (j:ℝ) ≤ d ∧
      deviation h k = deviation h (2*h+j) := by
    rcases le_total (2*h) k with t|t
    · have a : ((k-2*h:ℕ):ℝ) ≤ d := by
        rw [Nat.cast_sub t];push_cast;exact (abs_le.mp hk).2
      exact ⟨_,by exact_mod_cast a.trans hd,a,by rw [Nat.add_sub_of_le t]⟩
    · have a : ((2*h-k:ℕ):ℝ) ≤ d := by
        rw [Nat.cast_sub t];push_cast;linarith [(abs_le.mp hk).1]
      have z : 2*h-k ≤ h := by exact_mod_cast a.trans hd
      exact ⟨_,z,a,(show deviation h k = deviation h (2*h-(2*h-k)) by
        rw [Nat.sub_sub_self t]).trans (dev_negative z)⟩
  rw [w]
  refine (dev_bound hh hj).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2) (by positivity)
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 4) (by positivity)

lemma abs_ratio {x y ε : ℝ} (hx : 0 < x) (hy : 0 < y) (hε : ε ≤ 1)
    (he : |log x-log y| ≤ ε) : |x-y| ≤ 2*ε*y := by
  have d := (Real.abs_exp_sub_one_le (he.trans hε)).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [Real.exp_sub,Real.exp_log hx,Real.exp_log hy] at d
  rw [show x-y = (x/y-1)*y by field_simp,abs_mul,abs_of_pos hy]
  exact mul_le_mul_of_nonneg_right d hy.le

theorem relative {h k : ℕ} {d ε : ℝ} (hh : 0 < h)
    (hk : |(k:ℝ)-2*h| ≤ d) (hd : d ≤ h)
    (he : 1/(h:ℝ) + d^2/h^2 + d^4/h^3 ≤ ε) (hs : ε ≤ 1) :
    |prob (4*h) k - density h k| ≤ 2*ε*density h k := by
  have z : k ≤ 4*h := by
    have : (k:ℝ) ≤ 4*h := by linarith [(abs_le.mp hk).2,(show (0:ℝ) ≤ h by positivity)]
    exact_mod_cast this
  exact abs_ratio (prob_pos z) (density_pos hh _) hs ((band_bound hh hk hd).trans he)

#print axioms relative
end FourSelmer.Gaussian
