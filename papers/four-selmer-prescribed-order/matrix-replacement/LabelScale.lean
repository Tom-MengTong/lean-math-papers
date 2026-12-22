import SourceBatches
open Finset Real Filter
namespace FourSelmer.NormGrid
noncomputable section

/-- Exponential budgets for finite heights. -/
def cap (h : ℕ) (c : ℝ) := exp (c*(h:ℝ)^2)
lemma cap_pos (h : ℕ) (c : ℝ) : 0 < cap h c := exp_pos _
lemma cap_mono (h : ℕ) : Monotone (cap h) := fun _ _ he =>
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right he (sq_nonneg _))
lemma cap_mul (h : ℕ) (c d : ℝ) : cap h c * cap h d = cap h (c+d) := by
  rw [cap,cap,cap,←exp_add,add_mul]
lemma cap_pow (h : ℕ) (c : ℝ) (j : ℕ) : cap h c ^ j = cap h (j*c) := by
  rw [cap,cap,← exp_nat_mul,mul_assoc]

variable {h j : ℕ} {X Y : ℝ} {Q : Finset ℕ}
lemma cap_two (hh : 1 ≤ h) : 2 ≤ cap h 1 := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  unfold cap
  linarith [add_one_le_exp (1 * (h:ℝ)^2),one_le_pow₀ h1 (n:=2)]

lemma cap_sqrt (hh : 1 ≤ h) : exp (√(h:ℝ)) ≤ cap h 1 := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  rw [cap,one_mul,exp_le_exp]
  have h2 : (h:ℝ) ≤ h^2 := by nlinarith
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,h2⟩).trans h2

theorem Scale.cap_X (S : Scale X h Q) (c : ℝ) (hc : 0 ≤ c) :
    cap h c ≤ X^(c/1000000) := by
  rw [rpow_def_of_pos (zero_lt_one.trans_le S.large),cap,exp_le_exp]
  exact (mul_le_mul_of_nonneg_left S.height hc).trans_eq (by ring)

def ceiling (h : ℕ) := ⌊cap h 81⌋₊
lemma ceiling_le (h : ℕ) : (ceiling h:ℝ) ≤ cap h 81 := Nat.floor_le (cap_pos _ _).le

lemma small_factor (hh : 1 ≤ h) {z A : ℕ} (hz : 0 < z) (hzo : z^2 < 2*A)
    (hA : (A:ℝ) ≤ cap h 160) : z ∈ Ioc 0 (ceiling h) := by
  refine mem_Ioc.mpr ⟨hz,Nat.le_floor ?_⟩
  have hu : (z:ℝ)^2 ≤ 2 * (A:ℝ) := by exact_mod_cast hzo.le
  apply le_of_sq_le_sq _ (cap_pos _ _).le
  refine hu.trans ((mul_le_mul (cap_two hh) hA (by positivity) (cap_pos _ _).le).trans ?_)
  rw [cap_mul,cap_pow]
  apply cap_mono
  norm_num

lemma den_le (i : ℕ) (hi : i ∈ Ioc 0 (ceiling h)) : (i:ℝ) ≤ cap h 161 :=
  (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans ((ceiling_le h).trans (cap_mono _ (by norm_num)))

lemma den_pair (hh : 1 ≤ h) {z z' A B : ℕ}
    (hz : z^2 < 2*A) (hz' : z'^2 < 2*B)
    (ha : (A:ℝ) ≤ cap h 160) (hb : (B:ℝ) ≤ cap h 160) :
    ((z*z':ℕ):ℝ) ≤ cap h 161 := by
  have H : ((z*z':ℕ):ℝ)^2 ≤ (2 * (A:ℝ)) * (2 * (B:ℝ)) := by
    exact_mod_cast (show (z*z')^2 ≤ (2*A)*(2*B) by
      rw [mul_pow]; exact Nat.mul_le_mul hz.le hz'.le)
  have h1 := mul_le_mul (cap_two hh) ha (by positivity) (cap_pos _ _).le
  have h2 := mul_le_mul (cap_two hh) hb (by positivity) (cap_pos _ _).le
  apply le_of_sq_le_sq _ (cap_pos _ _).le
  rw [cap_mul] at h1 h2
  rw [sq (cap h 161),show (161:ℝ)=1+160 by norm_num]
  exact H.trans (mul_le_mul h1 h2 (by positivity) (cap_pos _ _).le)

#print axioms small_factor
#print axioms den_pair
end
end FourSelmer.NormGrid
