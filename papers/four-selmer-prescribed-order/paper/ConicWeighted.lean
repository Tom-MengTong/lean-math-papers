import ConicRectangle
import ConicRounded

/-! All residue classes at once. A single main term is valid for any
bounded complex test, so mean-zero cancellation is exact. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {m R : ℕ} [NeZero m] [NeZero R]

def discrepancy (m R H J : ℕ) :=
  (R:ℝ)^2 * roundedErr m ((H:ℝ)/R) ((J:ℝ)/R) / (m:ℝ)^2

theorem aggregate (ho : Odd m) (hs : Squarefree m) (A b a c : ℤ)
    (hA : IsUnit (A:ZMod m)) (hb : IsUnit (b:ZMod m)) (hr : R.Coprime m)
    (H J : ℕ) (F : Pair R → ℂ) (hF : ∀ w, ‖F w‖ ≤ 1) :
    ‖(m:ℂ)^2 * rectangle m A b a c H J F -
      (∑ w, F w) * centre A b m ((H:ℝ)/R) ((J:ℝ)/R)‖ ≤
    (R:ℝ)^2 * roundedErr m ((H:ℝ)/R) ((J:ℝ)/R) := by
  rw [classwise,← shift_sum a c F,mul_sum,sum_mul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ : Pair R => roundedErr m ((H:ℝ)/R) ((J:ℝ)/R)) ?_).trans_eq ?_
  · intro w _
    rw [mul_left_comm,← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (show ‖shift a c F w‖ ≤ 1 from hF _)).trans
      (centred_error ho hs A b hA hb _ ((ZMod.isUnit_iff_coprime R m).mpr hr) _ _
        (by positivity) (width_near H w.1) (width_near J w.2))
  · simp [Pair,ZMod.card,pow_two]

theorem mean_zero (ho : Odd m) (hs : Squarefree m) (A b a c : ℤ)
    (hA : IsUnit (A:ZMod m)) (hb : IsUnit (b:ZMod m)) (hr : R.Coprime m)
    (H J : ℕ) (F : Pair R → ℂ) (hF : ∀ w, ‖F w‖ ≤ 1) (h0 : (∑ w, F w)=0) :
    ‖rectangle m A b a c H J F‖ ≤ discrepancy m R H J := by
  have he := aggregate ho hs A b a c hA hb hr H J F hF
  rw [h0,zero_mul,sub_zero,norm_mul,norm_pow,Complex.norm_natCast,mul_comm] at he
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  exact (le_div_iff₀ (by positivity)).mpr he

theorem constant_one (ho : Odd m) (hs : Squarefree m) (A b a c : ℤ)
    (hA : IsUnit (A:ZMod m)) (hb : IsUnit (b:ZMod m)) (hr : R.Coprime m) (H J : ℕ) :
    ‖rectangle m A b a c H J (fun _ : Pair R => 1)‖ ≤
    mult m * ((H:ℝ)*J/m) + discrepancy m R H J := by
  have hr0 : (R:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne R
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have he := aggregate ho hs A b a c hA hb hr H J (fun _ => 1) (by simp)
  have hg := (norm_le_norm_sub_add _ _).trans (add_le_add_left he _)
  rw [norm_mul,norm_pow,Complex.norm_natCast] at hg
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (m:ℝ)^2 by positivity)
  refine hg.trans ?_
  simp only [sum_const,card_univ,Pair,Fintype.card_prod,ZMod.card,nsmul_eq_mul,mul_one,
    norm_mul,centre,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ (H:ℝ)/R by positivity), abs_of_nonneg (show 0 ≤ (J:ℝ)/R by positivity)]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (zeros_le ho hs A b hA hb) (by positivity)) (by positivity)) _).trans_eq ?_
  unfold discrepancy
  push_cast
  field_simp
  ring

#print axioms aggregate
#print axioms mean_zero
#print axioms constant_one
end
end FourSelmer.Conic
