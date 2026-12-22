import QMixedFreq
import QRecover
/-! Zero-frequency coefficient as a finite sum on the translate s+Rz.
Summation uses the product modulus, never an inverse of R modulo l. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {l R : ℕ} [NeZero l] [NeZero R]
def progress (R : ℕ) (h : ℤ) (a : (ZMod l)ˣ) (s : ℤ) :=
  ∑ z : ZMod l, coord h a ((s:ZMod l)+(R:ZMod l)*z)

lemma progress_sum (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) :
    (∑ w : ZMod R, ∑ z : ZMod l, localTerm h a s (probe R w z)) = progress R h a s.val := by
  have he (w : ZMod R) (z : ZMod l) : ((probe R w z:ℤ):ZMod R) = w := by
    rw [probe]
    simp
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · simp only [localTerm,he]
    simp [progress,probe]
  · intro w _ hw
    exact sum_eq_zero fun z _ => by rw [localTerm,he,ite_eq_right hw]

lemma zero_line (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) :
    (∑ v : ZMod R, ∑ c : ZMod l, if freq v c = 0 then slot h a s v c else 0) =
      progress R h a s.val := by
  have hR : 0 < R := NeZero.pos R
  have hl : 0 < l := NeZero.pos l
  apply mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hR.ne') (Nat.cast_ne_zero.mpr hl.ne') : (R:ℂ)*l ≠ 0)
  trans ∑ vc : ZMod R × ZMod l, ∑ wz : ZMod R × ZMod l,
    slot h a s vc.1 vc.2 * E (freq vc.1 vc.2 * probe R wz.1 wz.2)
  · rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro v _
    rw [sum_mul]
    apply sum_congr rfl
    intro c _
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum,probe_sum]
    split <;> simp
  rw [sum_comm,Fintype.sum_prod_type,←progress_sum,sum_mul]
  apply sum_congr rfl
  intro w _
  rw [sum_mul]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  exact (recover h a s (probe R w z)).trans (mul_comm _ _)

#print axioms zero_line
end
end FourSelmer.Arc.Expand
