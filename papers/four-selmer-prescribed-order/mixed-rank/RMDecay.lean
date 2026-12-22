import RMExpense
import OtherRows
/-! An explicit exponential saving uniform in the tuple. -/
open Real
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag

lemma scale_le {h : ℕ} (hh : 65536 ≤ h) :
    (h.sqrt:ℝ) ≤ (h:ℝ)/256 ∧ ((h/256:ℕ):ℝ) ≤ (h:ℝ)/256 ∧
    (h:ℝ)/512 ≤ (h/256:ℕ) := by
  have ht : h.sqrt^2 ≤ h := Nat.le_sqrt'.mp le_rfl
  have hs : 256*h.sqrt ≤ h := by
    by_cases he : 256 ≤ h.sqrt
    · nlinarith
    · omega
  have hs' : 256*(h.sqrt:ℝ) ≤ h := by exact_mod_cast hs
  have he : 256*((h/256:ℕ):ℝ) ≤ h := by exact_mod_cast (show 256*(h/256) ≤ h by omega)
  have hu : (h:ℝ) ≤ 512*((h/256:ℕ):ℝ) := by exact_mod_cast (show h ≤ 512*(h/256) by omega)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem decay {h : ℕ} (hh : 65536 ≤ h) :
    rate h (2*h) (h/256) ≤ 14*exp (-(h:ℝ)/1024) := by
  obtain ⟨hs,hu,hl⟩ := scale_le hh
  have ht : (2:ℝ)⁻¹ ≤ exp (-(1:ℝ)/2) := by
    rw [← log_le_iff_le_exp (by norm_num),log_inv]
    linarith [half_le_log_two]
  have he : (2:ℝ)⁻¹^(h/256) ≤ exp (-(h:ℝ)/1024) := by
    refine (pow_le_pow_left₀ (by norm_num) ht (h/256)).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    linarith
  have h1 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have h2 : (31:ℝ)/32 ≤ exp (-1/32) := by linarith [add_one_le_exp ((-1:ℝ)/32)]
  have hb : (2:ℝ)^(2*(h/256)) * kernelScale h (2*h) ≤ exp (-(h:ℝ)/1024) := by
    unfold kernelScale
    calc
      _ ≤ exp 1 ^(2*(h/256)) * (exp 1 ^h.sqrt * exp (-1/32)^(2*h)) := by gcongr
      _ ≤ _ := by
        rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) h]
  unfold rate
  linarith

#print axioms decay
end FourSelmer.Diag
