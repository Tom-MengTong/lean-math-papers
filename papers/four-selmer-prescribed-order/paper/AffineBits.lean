import AffineCharacter
import Mathlib.Tactic.NormNum

/-! Exact joint cell counts, including the convention at each of the
two roots. The deviation of four times a cell count is at most five. -/
open Finset
namespace FourSelmer.Signs
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {l k : F}

def bit (x : F) : Bool := decide (quadraticChar F x = 1)
def pm (u : Bool) : ℤ := if u then 1 else -1
def cell (l k : F) (u v : Bool) :=
  univ.filter fun x => bit x = u ∧ bit (l*x+k) = v

theorem cell_count (ho : ringChar F ≠ 2) (hl : l ≠ 0) (hk : k ≠ 0) (u v : Bool) :
    4*((cell l k u v).card:ℤ) - Fintype.card F =
    -pm u - pm v + pm u*pm v*
      (-quadraticChar F l - quadraticChar F k - quadraticChar F (-k/l)) := by
  have he (x y : F) : (if bit x=u ∧ bit y=v then (4:ℤ) else 0) =
      1 + pm u*sign x + pm v*sign y + (pm u*pm v)*(sign x*sign y) := by
    by_cases h : quadraticChar F x = 1 <;> by_cases h' : quadraticChar F y = 1 <;>
      simp only [bit,sign,h,h'] <;> cases u <;> cases v <;> norm_num [pm]
  have ha : (∑ x : F, sign (l*x+k)) = -1 :=
    (Equiv.sum_comp ((Equiv.mulLeft₀ l hl).trans (Equiv.addRight k)) sign).trans (sign_sum ho)
  have h : 4*((cell l k u v).card:ℤ) =
      ∑ x : F, if bit x=u ∧ bit (l*x+k)=v then (4:ℤ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [h]
  simp only [he,sum_add_distrib,← mul_sum,sign_sum ho,ha,sign_product_sum ho hl hk,
    sum_const,card_univ,nsmul_eq_mul]
  ring

theorem cell_error (ho : ringChar F ≠ 2) (hl : l ≠ 0) (hk : k ≠ 0) (u v : Bool) :
    |4*((cell l k u v).card:ℤ) - Fintype.card F| ≤ 5 := by
  have hd (x : F) (hx : x ≠ 0) : -1 ≤ quadraticChar F x ∧ quadraticChar F x ≤ 1 := by
    rcases quadraticChar_dichotomy hx with h | h <;> omega
  have h1 := hd l hl
  have h2 := hd k hk
  have h3 := hd (-k/l) (div_ne_zero (neg_ne_zero.mpr hk) hl)
  rw [cell_count ho hl hk]
  cases u <;> cases v <;> norm_num [pm,abs_le] at * <;> omega

#print axioms cell_count
#print axioms cell_error
end
end FourSelmer.Signs
