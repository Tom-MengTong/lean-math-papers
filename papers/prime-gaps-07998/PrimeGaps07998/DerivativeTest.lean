import PrimeGaps07998.SecondTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Mean-value passage from the ordinary second derivative to integer
frequencies. The last step needs the function up to b+1. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc

def Slopes (g : ℝ → ℝ) (A B l u : ℝ) :=
  ∀ x ∈ Set.Icc A B, ∃ d : ℝ, HasDerivAt g d x ∧ l ≤ d ∧ d ≤ u

theorem Slopes.between {g : ℝ → ℝ} {A B l u : ℝ} (h : Slopes g A B l u)
    {x y : ℝ} (hx : A ≤ x) (hy : y ≤ B) (he : x ≤ y) :
    l * (y-x) ≤ g y - g x ∧ g y - g x ≤ u * (y-x) := by
  rcases he.eq_or_lt with rfl|hlt
  · simp
  have sub := Set.Icc_subset_Icc hx hy
  have hd : DifferentiableOn ℝ g (Set.Icc x y) :=
    fun t ht => (h t (sub ht)).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,heq⟩ := exists_deriv_eq_slope g hlt hd.continuousOn
    (hd.mono Set.Ioo_subset_Icc_self)
  obtain ⟨d,hd',hl,hu⟩ := h t (sub (Set.Ioo_subset_Icc_self ht))
  rw [hd'.deriv] at heq
  rw [heq,le_div_iff₀ (sub_pos.mpr hlt)] at hl
  rw [heq,div_le_iff₀ (sub_pos.mpr hlt)] at hu
  exact ⟨hl,hu⟩

def sample (F : ℝ → ℝ) (n : ℤ) := F n

theorem derivative_curve {F g : ℝ → ℝ} {a b : ℤ} {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (hF : ∀ x ∈ Set.Icc (a:ℝ) (b+1:ℝ), HasDerivAt F (g x) x)
    (hg : Slopes g (a:ℝ) (b+1:ℝ) l u) :
    Curve (sample F) a b l u := by
  have h : Slopes (fun x => F (x+1) - F x) a b l u := by
    intro x hx
    have h1 : x+1 ≤ (b:ℝ)+1 := by linarith [hx.2]
    have hf := (hF (x+1) ⟨by linarith [hx.1],h1⟩).comp x
      ((hasDerivAt_id' x).add_const 1)
    have hf' := hF x ⟨hx.1,by linarith [hx.2]⟩
    have he := hg.between hx.1 h1 (by linarith)
    rw [add_sub_cancel_left,mul_one,mul_one] at he
    exact ⟨g (x+1)-g x,by simpa only [Function.comp_def,mul_one] using hf.fun_sub hf',he⟩
  refine ⟨hl,hu,?_⟩
  intro i hi j hj hij
  have hh := h.between (Int.cast_le.mpr (Finset.mem_Icc.mp hi).1)
    (Int.cast_le.mpr (Finset.mem_Icc.mp hj).2) (Int.cast_le.mpr hij)
  simpa only [sample,inc,Int.cast_add,Int.cast_one] using hh

theorem derivative_second {F g : ℝ → ℝ} {a b : ℤ} {l u : ℝ}
    (hab : a ≤ b) (hl : 0 < l) (hu : l ≤ u)
    (hF : ∀ x ∈ Set.Icc (a:ℝ) (b+1:ℝ), HasDerivAt F (g x) x)
    (hg : Slopes g (a:ℝ) (b+1:ℝ) l u) :
    ‖segment (sample F) a b‖ ≤ (u * ((b:ℝ)-a+1) + 2) * (10 / Real.sqrt l) :=
  (derivative_curve hl hu hF hg).second hab

theorem segment_opposite (F : ℝ → ℝ) (a b : ℤ) :
    ‖segment (sample (-F)) a b‖ = ‖segment (sample F) a b‖ := by
  simp only [segment,sample,Pi.neg_apply,e_neg,← map_sum]
  exact Complex.norm_conj _

end PrimeGaps.Osc
