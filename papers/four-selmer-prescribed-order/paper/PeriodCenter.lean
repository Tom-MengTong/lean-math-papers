import PeriodGram

/-! Subtract the complete mean of each bounded test before multiplying
by its column weight. The only periods used in the proof are positive. -/
open Finset
namespace FourSelmer.Period
noncomputable section

def mean (d : ℕ) (f : ZMod d → ℂ) : ℂ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    (∑ x, f x) / (d:ℂ)

def centered (w : ℕ → ℂ) (F : Tests) : Tests :=
  fun d x => w d * (F d x - mean d (F d))

theorem mean_norm (d : ℕ) [NeZero d] (f : ZMod d → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) : ‖mean d f‖ ≤ 1 := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [mean,dite_eq_right (NeZero.ne d),norm_div,Complex.norm_natCast,div_le_iff₀ hd]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hf x).trans_eq (by simp [ZMod.card]))

theorem centered_zero (d : ℕ) [NeZero d] (w : ℕ → ℂ) (F : Tests) :
    ∑ x, centered w F d x = 0 := by
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [centered,← mul_sum,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [mean,dite_eq_right (NeZero.ne d),mul_div_cancel₀ _ hd,sub_self,mul_zero]

theorem controlled {D : Finset ℕ} {C : ℝ}
    (hp : ∀ d ∈ D, 0 < d) (hc : ∀ d ∈ D, (d:ℝ) ≤ C)
    (w : ℕ → ℂ) (hw : ∀ d ∈ D, ‖w d‖ ≤ 1) (F : Tests)
    (hf : ∀ d ∈ D, ∀ x, ‖F d x‖ ≤ 1) :
    Controlled D (centered w F) 2 C := by
  refine ⟨hp,?_,hc,fun d _ _ => centered_zero d w F⟩
  intro d hd x
  have : NeZero d := ⟨(hp d hd).ne'⟩
  rw [centered,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw d hd)).trans
    ((norm_sub_le _ _).trans ((add_le_add (hf d hd x) (mean_norm d _ (hf d hd))).trans_eq
      (by norm_num)))

#print axioms centered_zero
#print axioms controlled
end
end FourSelmer.Period
