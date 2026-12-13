import PrimeGaps07998.SharpError
import PrimeGaps07998.ThinTest

/-! Integrate the signed finite form before estimating. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open MeasureTheory Finset

theorem remove_scale (N : ℕ) (f : Column) (G : ℕ → ℝ) (c : ℝ) :
    remove N f (fun r => c * G r) = c * remove N f G := by
  simp only [remove, form, mul_sub, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  ring

theorem remove_integral (N : ℕ) (f : Column) (G : ℝ → ℕ → ℝ) (F : ℕ → ℝ) (c : ℝ)
    (hi : ∀ r : ℕ, 0 < r → IntegrableOn (fun u => G u r) strip)
    (h : ∀ r : ℕ, 0 < r → (∫ u in strip, G u r) = c * F r) :
    IntegrableOn (fun u => remove N f (G u)) strip ∧
    (∫ u in strip, remove N f (G u)) = c * remove N f F := by
  have he (d : ℕ) (hd : d ∈ Icc 1 N) (e : ℕ) (he : e ∈ Icc 1 N) :
      IntegrableOn (fun u => f d * f e * G u (d*e)) strip :=
    (hi _ (Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1)).const_mul _
  have hd (d : ℕ) (hd : d ∈ Icc 1 N) :
      IntegrableOn (fun u => ∑ e ∈ Icc 1 N, f d * f e * G u (d*e)) strip :=
    integrable_finsetSum _ (he d hd)
  have hf : IntegrableOn (fun u => form N (G u) f f) strip := integrable_finsetSum _ hd
  refine ⟨hf.sub (hi 1 one_pos), ?_⟩
  unfold remove
  rw [integral_sub hf (hi 1 one_pos),h 1 one_pos,mul_sub]
  unfold form
  rw [integral_finsetSum _ hd,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun d hd' => ?_
  rw [integral_finsetSum _ (he d hd'),Finset.mul_sum]
  refine sum_congr rfl fun e he' => ?_
  rw [integral_const_mul,h _ (Nat.mul_pos (mem_Icc.mp hd').1 (mem_Icc.mp he').1)]
  ring

end PrimeGaps.Sharp
