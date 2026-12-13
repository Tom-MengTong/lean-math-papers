import PrimeGaps07998.DistanceError

/-!
# A positive majorant at the jumps

All smaller Fejér kernels enter with harmonic weights. This avoids
rounding a scale at the last dyadic boundary. At t = 0 we use all J terms.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Osc Real
open scoped ComplexConjugate

def jump (J : ℕ) (t : ℝ) := 1 + ∑ n ∈ Icc 1 J, F n t / n
def charge (J : ℕ) (t : ℝ) := (512:ℝ)/J * jump J t

theorem jump_nonneg (J : ℕ) (t : ℝ) : 0 ≤ jump J t :=
  add_nonneg zero_le_one (sum_nonneg (fun _ _ =>
    div_nonneg (F_nonneg _ _) (Nat.cast_nonneg _)))

theorem charge_nonneg (J : ℕ) (t : ℝ) : 0 ≤ charge J t :=
  mul_nonneg (by positivity) (jump_nonneg J t)

variable {J H : ℕ} {t : ℝ}

theorem jump_lower (ht : 0 ≤ t) (h : H ≤ J) (hsmall : 8*H*t ≤ 1) :
    1 + (H:ℝ)/4 ≤ jump J t := by
  refine add_le_add_right ?_ _
  calc
    _ = ∑ _ ∈ Icc 1 H, (1:ℝ)/4 := by
      simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul];ring
    _ ≤ ∑ n ∈ Icc 1 H, F n t / n := by
      refine sum_le_sum ?_
      intro n hn
      obtain ⟨h₀,h₁⟩ := mem_Icc.mp hn
      exact lower h₀ ht (le_trans (by gcongr) hsmall)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
      (fun _ _ _ => div_nonneg (F_nonneg _ _) (Nat.cast_nonneg _))

theorem major_half (hj : 0 < J) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    |error J t| ≤ charge J t := by
  have hp : (0:ℝ) < J := by exact_mod_cast hj
  obtain ⟨hl,hr⟩ := first_half hj ht hu
  rw [abs_of_nonneg hl,charge,div_mul_eq_mul_div,le_div_iff₀ hp]
  rcases le_total (8*J*t) 1 with h|h
  · linarith only [jump_lower ht (le_refl J) h,mul_le_mul_of_nonneg_right hr hp.le,hp]
  have ht' : 0 < t := ht.lt_of_ne (by rintro rfl; norm_num at h)
  let H := ⌊1/(8*t)⌋₊
  have hf : (H:ℝ) ≤ 1/(8*t) := Nat.floor_le (by positivity)
  have hH : H ≤ J := Nat.cast_le (α:=ℝ) |>.mp
    (hf.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [h])))
  have hc := jump_lower ht hH (by linarith only [(le_div_iff₀ (by positivity)).mp hf])
  have hf' : 1/(8*t) < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have h1 : error J t * J ≤ 16/t := by
    refine (mul_le_mul_of_nonneg_right (first_half_away hj ht' hu) hp.le).trans_eq ?_
    field_simp
  have h2 : 16/t = 128*(1/(8*t)) := by ring
  linarith only [hc,hf',h1,h2]

theorem reflect (k : ℕ) (t : ℝ) : e (k*(1-t)) = conj (e (k*t)) := by
  rw [mul_sub,mul_one,sub_eq_add_neg,e_add,e_neg]
  have h : e k = 1 := by simpa only [Int.cast_natCast] using e_int (k:ℤ)
  rw [h,one_mul]

theorem reflect_error (J : ℕ) (t : ℝ) : error J (1-t) = -error J t := by
  simp only [error,poly,reflect,Complex.conj_im,mul_neg,sum_neg_distrib]
  ring

theorem reflect_charge (J : ℕ) (t : ℝ) : charge J (1-t) = charge J t := by
  simp only [charge,jump,F,geom,reflect,← map_sum,Complex.norm_conj]

theorem major (hj : 0 < J) (ht : 0 ≤ t) (hu : t ≤ 1) : |error J t| ≤ charge J t := by
  rcases le_total t (1/2) with he|he
  · exact major_half hj ht he
  have hm := major_half hj (sub_nonneg.mpr hu) (by linarith)
  rwa [reflect_error,abs_neg,reflect_charge] at hm

end PrimeGaps.Fejer
