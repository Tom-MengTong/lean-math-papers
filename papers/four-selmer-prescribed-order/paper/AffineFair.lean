import AffineBits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! One-prime comparison against a uniform independent pair. A complex
test is allowed, without any symmetry assumption on its four values. -/
open Finset
namespace FourSelmer.Signs
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {l k : F}

abbrev Bits := Bool × Bool
def read (l k x : F) : Bits := (bit x,bit (l*x+k))

theorem weighted_cells (l k : F) (f : Bits → ℂ) :
    ∑ x, f (read l k x) = ∑ b : Bits, ((cell l k b.1 b.2).card:ℂ) * f b := by
  rw [← sum_fiberwise' univ (read l k) f]
  refine sum_congr rfl fun b _ => ?_
  have he : (univ.filter fun x => read l k x = b) = cell l k b.1 b.2 := by
    ext x
    simp [read,cell,Prod.ext_iff]
  rw [he,sum_const,nsmul_eq_mul]

theorem single_cell (ho : ringChar F ≠ 2) (hl : l ≠ 0) (hk : k ≠ 0) (b : Bits) :
    ‖4*((cell l k b.1 b.2).card:ℂ) - Fintype.card F‖ ≤ 5 := by
  have h := cell_error ho hl hk b.1 b.2
  have h' : |4*((cell l k b.1 b.2).card:ℝ) - Fintype.card F| ≤ 5 := by exact_mod_cast h
  rw [← Real.norm_eq_abs,← Complex.norm_real] at h'
  push_cast at h'
  exact h'

theorem local_fair (ho : ringChar F ≠ 2) (hl : l ≠ 0) (hk : k ≠ 0)
    (f : Bits → ℂ) (hf : ∀ b, ‖f b‖ ≤ 1) :
    ‖(∑ x, f (read l k x)) / (Fintype.card F:ℂ) - (∑ b, f b) / 4‖ ≤
      5 / (Fintype.card F:ℝ) := by
  have hp : 0 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : (Fintype.card F:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [weighted_cells]
  let g := fun b : Bits => (4*((cell l k b.1 b.2).card:ℂ) - Fintype.card F)*f b
  have he : (∑ b : Bits, ((cell l k b.1 b.2).card:ℂ) * f b) / (Fintype.card F:ℂ)
      - (∑ b, f b) / 4 = (∑ b, g b) / (4 * Fintype.card F:ℂ) := by
    simp only [g,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    field_simp
  rw [he,norm_div,norm_mul,Complex.norm_natCast]
  have h5 : ‖∑ b, g b‖ ≤ 20 := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g:=fun _ => (5:ℝ)) ?_).trans_eq ?_
    · intro b _
      unfold g
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hf b)).trans (single_cell ho hl hk b)
    · norm_num [Bits]
  rw [show ‖(4:ℂ)‖ = 4 by norm_num]
  exact (div_le_div_of_nonneg_right h5 (by positivity)).trans_eq (by field_simp; ring)

#print axioms weighted_cells
#print axioms local_fair
end
end FourSelmer.Signs
