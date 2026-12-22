import RegionScale

/-! One rectangle for all rows and both one-source cases. Its
horizontal length is allowed the factor E80, its vertical length
does not depend on the source index. -/
open Finset Real FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
variable {X F : ℝ} {h j : ℕ}
def rad (X F H : ℝ) := ⌈2*F*H*√X⌉₊
def wide (X F : ℝ) (h : ℕ) := rad X F (cap h 80)
def narrow (X F : ℝ) := rad X F 1
def region (X F : ℝ) (h : ℕ) : Rect where
  a := -(wide X F h : ℤ)
  c := -(narrow X F : ℤ)
  H := 2*wide X F h
  J := 2*narrow X F

lemma cap_ge_one (h : ℕ) {c : ℝ} (hc : 0 ≤ c) : 1 ≤ cap h c :=
  one_le_exp_iff.mpr (mul_nonneg hc (sq_nonneg _))

namespace Range
variable (r : Range X F h j)
include r

lemma fx : X ≤ F*X := le_mul_of_one_le_left (zero_le_one.trans r.hx) r.hf
lemma fs : √X ≤ F*√X := le_mul_of_one_le_left (sqrt_nonneg _) r.hf
lemma small : F ≤ X := by
  have ht := r.hf
  exact (show F ≤ cap h 1 by linarith [r.tiny]).trans
    (((cap_mono h (show (1:ℝ) ≤ 321 by norm_num)).trans r.high).trans
      (sqrt_le_self_iff.mpr (Or.inr r.hx)))

lemma rad_lower {H : ℝ} (hh : 1 ≤ H) : 2*√X ≤ (rad X F H:ℝ) := by
  refine le_trans ?_ (Nat.le_ceil _)
  have hf := r.hf
  calc
    _ = 2*1*1*√X := by ring
    _ ≤ _ := by gcongr

lemma rad_upper {H : ℝ} (hh : 1 ≤ H) : (rad X F H:ℝ) ≤ 3*F*H*√X := by
  have hx := one_le_sqrt.mpr r.hx
  have hf := r.hf
  have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf hh) hx
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*F*H*√X)).le.trans (by linarith)

lemma base : 2 ≤ wide X F h := by
  have hh := r.rad_lower (cap_ge_one h (show (0:ℝ) ≤ 80 by norm_num))
  have hl : 2 ≤ (wide X F h:ℝ) :=
    (show (2:ℝ) ≤ 2 * √X by linarith [one_le_sqrt.mpr r.hx]).trans hh
  exact_mod_cast hl

lemma larger : narrow X F ≤ wide X F h := by
  have hf := r.hf
  apply Nat.ceil_mono
  have hh : 1 ≤ cap h 80 := cap_ge_one h (by norm_num)
  gcongr

lemma rad_le : (wide X F h:ℝ) ≤ cap h 81 * √X := by
  refine (r.rad_upper (cap_ge_one h (by norm_num : (0:ℝ) ≤ 80))).trans ?_
  have hf := r.hf
  have h' : 3*F ≤ cap h 1 := by linarith [r.tiny]
  have h1 := mul_le_mul_of_nonneg_right h' (cap_pos h 80).le
  rw [cap_mul,show (1:ℝ)+80=81 by norm_num] at h1
  exact mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)

lemma area : ((region X F h).H:ℝ)*(region X F h).J ≤ F*X*cap h 81 := by
  have h1 : (wide X F h:ℝ) ≤ 3*F*cap h 80*√X :=
    r.rad_upper (cap_ge_one h (by norm_num))
  have h2 : (narrow X F:ℝ) ≤ 3*F*1*√X := r.rad_upper le_rfl
  have hf := r.hf
  have hx := r.hx
  have he := cap_pos h 80
  simp only [region,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 2*(3*F*cap h 80*√X) * (2*(3*F*1*√X)) := by gcongr
    _ = F*X*(36*F*cap h 80) := by
      conv_rhs => rw [←sq_sqrt (zero_le_one.trans hx)]
      ring
    _ ≤ F*X*(cap h 1*cap h 80) := by gcongr; exact r.tiny
    _ = _ := by rw [cap_mul]; norm_num

lemma fits : √X ≤ F*(region X F h).H ∧ √X ≤ F*(region X F h).J := by
  have h1 : 2*√X ≤ (wide X F h:ℝ) := r.rad_lower (cap_ge_one h (by norm_num))
  have h2 : 2*√X ≤ (narrow X F:ℝ) := r.rad_lower le_rfl
  have hf := r.hf
  simp only [region,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · exact (show √X ≤ 2*(wide X F h:ℝ) by linarith [sqrt_nonneg X]).trans
      (le_mul_of_one_le_left (by positivity) hf)
  · exact (show √X ≤ 2*(narrow X F:ℝ) by linarith [sqrt_nonneg X]).trans
      (le_mul_of_one_le_left (by positivity) hf)

#print axioms area
end Range
end
end FourSelmer.NormGrid
