import PrimeGaps07998.PaddedShift
import Mathlib.Analysis.Real.Pi.Bounds

/-! A finite Fejér polynomial normalized to have constant term one.
The norm-square identity accounts for the two frequency signs. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Osc Real
open scoped ComplexConjugate

def geom (J : ℕ) (t : ℝ) := ∑ k ∈ range J, e (k*t)
def F (J : ℕ) (t : ℝ) := ‖geom J t‖^2 / J
def gain (J k : ℕ) := ((J:ℝ)-k)/J

theorem F_nonneg (J : ℕ) (t : ℝ) : 0 ≤ F J t := by unfold F;positivity

theorem gain_le {J k : ℕ} (hk : k ∈ Icc 1 J) : 0 ≤ gain J k ∧ gain J k ≤ 1 := by
  obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
  have hj : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  rw [gain,div_le_iff₀ hj]
  have h : (k:ℝ) ≤ J := by exact_mod_cast hk'
  exact ⟨div_nonneg (sub_nonneg.mpr h) hj.le,by linarith [Nat.cast_nonneg (α:=ℝ) k]⟩

theorem real_e (t : ℝ) : (e t).re = cos (2*(π*t)) := Complex.exp_ofReal_mul_I_re _
theorem imag_e (t : ℝ) : (e t).im = sin (2*(π*t)) := Complex.exp_ofReal_mul_I_im _

theorem geom_last (J : ℕ) (t : ℝ) :
    e (J*t) * conj (geom J t) = ∑ k ∈ Icc 1 J, e (k*t) := by
  rw [geom,map_sum,mul_sum]
  refine sum_bij' (fun k _ => J-k) (fun k _ => J-k) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Icc,mem_range];intros;omega
  · simp only [mem_Icc,mem_range];intros;omega
  · simp only [mem_range];intros;omega
  · simp only [mem_Icc];intros;omega
  · intro k hk
    rw [Nat.cast_sub (mem_range.mp hk).le,sub_mul,sub_eq_add_neg,e_add,e_neg]

theorem geom_sq (J : ℕ) (t : ℝ) :
    ‖geom J t‖^2 = (J:ℝ) + 2* ∑ k ∈ Icc 1 J, ((J:ℝ)-k)*(e (k*t)).re := by
  induction J with
  | zero => simp [geom]
  | succ J ih =>
    have he : geom (J+1) t = e (J*t) + geom J t := by
      simp only [geom,sum_range_succ,add_comm]
    have hs (k : ℕ) : ((↑(J+1:ℕ):ℝ)-k)*(e (k*t)).re =
        ((J:ℝ)-k)*(e (k*t)).re + (e (k*t)).re := by push_cast;ring
    rw [he,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_e,ih,
      geom_last,Complex.re_sum,sum_Icc_succ_top (a:=1) (b:=J) (by omega)]
    simp only [hs,sum_add_distrib]
    push_cast
    ring

theorem expansion {J : ℕ} (hj : 0 < J) (t : ℝ) :
    F J t = 1 + 2 * ∑ k ∈ Icc 1 J, gain J k * (e (k*t)).re := by
  have hp : (0:ℝ) < J := by exact_mod_cast hj
  have he (k : ℕ) : gain J k * (e (k*t)).re =
      (((J:ℝ)-k)*(e (k*t)).re)/J := by rw [gain,div_mul_eq_mul_div]
  rw [F,geom_sq,add_div,div_self hp.ne']
  simp only [he,div_eq_mul_inv,← sum_mul]
  ring

end PrimeGaps.Fejer
