import PrimeGaps07998.SaddleArc

/-! A complete discrete transform. The coefficient of each mode is
the same for all X, apart from a real amplitude of bounded variation.
There is no integral with an unproved asymptotic remainder. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Finset Real Osc

def amplitude (Q s : ℝ) := √(s/Q)*tent Q s
def mode (Q X : ℝ) (l : ℕ) : ℂ := (amplitude Q (√(X/l)):ℂ) * e (2*√(l*X))
def transform (A Q X H : ℝ) := ∑ l ∈ spectrum H, gauss A Q l * mode Q X l

variable {A Q X H s t : ℝ} {l : ℕ}

theorem spectrum_size (h : 1 ≤ H) : ((spectrum H).card:ℝ) ≤ 5*H := by
  rw [spectrum,Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  exact Nat.floor_le (by linarith)

theorem spectrum_limits (hh : l ∈ spectrum H) : 1 ≤ (l:ℝ) ∧ (l:ℝ) ≤ 5*H := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hh
  exact ⟨by exact_mod_cast hl,(Nat.le_floor_iff' (by omega)).mp hu⟩

theorem mode_eq (hl : 1 ≤ (l:ℝ)) :
    leading A Q (√(X/l)) (√(√(X/l)/Q)) l = gauss A Q l * mode Q X l := by
  have hp : 0 < (l:ℝ) := by linarith
  have ht : √((l:ℝ)*X) = l*√(X/l) := by
    rw [← Real.sqrt_sq hp.le,← Real.sqrt_mul (sq_nonneg (l:ℝ))]
    congr 1;rw [Real.sqrt_sq hp.le];field_simp
  unfold leading mode amplitude
  rw [ht,← mul_assoc 2]
  push_cast
  ring

theorem formula (h : Scale A Q) (hh : 1 ≤ H) (hs : 1000*H ≤ A)
    (hl : Q^2/1024 ≤ X) (hu : X ≤ H*Q^2) :
    ‖full Q X - transform A Q X H‖ ≤ 102000000*H^2*A := by
  have ha := h.ap
  have hb : 0 < H := by linarith
  have ht (l : ℕ) (hl' : l ∈ spectrum H) :
      ‖(∑ q ∈ arc Q X l, value Q X q) - gauss A Q l * mode Q X l‖ ≤ 20000000*H*A := by
    obtain ⟨h₁,h₂⟩ := spectrum_limits hl'
    have hj : 0 < (l:ℝ) := by linarith
    have he : X = l*√(X/l)^2 := by
      have hp : 0 ≤ X := le_trans (by positivity) hl
      rw [sq_sqrt (by positivity),mul_div_cancel₀ _ hj.ne']
    rw [← mode_eq h₁]
    exact (arc_bound h h₁ he (by linarith) (sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  rw [split_arcs h.qb hh hu,transform,add_sub_assoc,← sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add (arc_zero h hl)
    ((norm_sum_le _ _).trans (sum_le_sum ht))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_right (spectrum_size hh) (by positivity : 0 ≤ 20000000*H*A)
  linarith only [hm,mul_le_mul_of_nonneg_right (one_le_pow₀ hh (n:=2)) ha.le,ha]

end PrimeGaps.Saddle
