import GrowthCost
import BitFourier
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Sqrt

/-! Count all auxiliary choices outside the moment. The three
padded bit strings cover the borrowed source, borrowed target
and Fourier index. A Boolean allows for the swap. -/
open Finset Real
namespace FourSelmer.Replace
noncomputable section

abbrev Tag (n h : ℕ) :=
  Σ t : Fin (Nat.sqrt h),
    ↥(powersetCard t.val (univ : Finset (Fin n))) ×
      (Fin 3 → Bits (Fin (t.val+1))) × Bool

theorem tag_count (n h : ℕ) :
    Fintype.card (Tag n h) =
      ∑ t : Fin (Nat.sqrt h), n.choose t.val * ((2^(t.val+1))^3 * 2) := by
  simp only [Tag,Bits,Bit,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,
    card_powersetCard,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Fintype.card_bool]

private theorem nat_exp {r : ℝ} (hr : 64 ≤ r) : 2*(r+1)^2 ≤ exp r := by
  have he : r ≤ 3 * exp (r/3) := by linarith [add_one_le_exp (r/3)]
  have he' := pow_le_pow_left₀ (by linarith) he 3
  rw [mul_pow,← exp_nat_mul] at he'
  norm_num at he'
  rw [show 3*(r/3)=r by ring] at he'
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg r),
    mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r by linarith)]

private theorem bit_exp (t : ℕ) : (2:ℝ)^t ≤ exp t := by
  have hb : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  simpa only [←exp_nat_mul,mul_one] using
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb t

theorem tag_cost {n h : ℕ} (hn : n ≤ 2*h) (hh : 4096 ≤ h) :
    2*(Fintype.card (Tag n h):ℝ) ≤ exp (2*(h:ℝ)) := by
  let r := Nat.sqrt h
  have hr : 64 ≤ r := Nat.le_sqrt.mpr hh
  have hr' : (64:ℝ) ≤ r := by exact_mod_cast hr
  have hs : (r:ℝ)^2 ≤ h := by exact_mod_cast Nat.sqrt_le' h
  have hu : (h:ℝ) < ((r:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' h
  have hn' : (n:ℝ) ≤ exp r :=
    (show (n:ℝ) ≤ 2*h by exact_mod_cast hn).trans ((by linarith :
      2*(h:ℝ) ≤ 2*((r:ℝ)+1)^2).trans (nat_exp hr'))
  have term (t : Fin r) :
      (n.choose t.val:ℝ)*(((2:ℝ)^(t.val+1))^3 * 2) ≤ exp h * (exp (3*(r:ℝ)) * 2) := by
    have ht : (t.val:ℝ)+1 ≤ r := by exact_mod_cast t.isLt
    have ht' : (t.val:ℝ) ≤ r := by linarith
    have hc : (n.choose t.val:ℝ) ≤ exp h := by
      refine (show (n.choose t.val:ℝ) ≤ (n:ℝ)^t.val by
        exact_mod_cast Nat.choose_le_pow n t.val).trans ?_
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' t.val).trans ?_
      rw [← exp_nat_mul]
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg r)]
    have hd : ((2:ℝ)^(t.val+1))^3 ≤ exp (3*(r:ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) (bit_exp (t.val+1)) 3).trans ?_
      rw [← exp_nat_mul]
      apply exp_le_exp.mpr
      push_cast
      linarith
    gcongr
  rw [tag_count,Nat.cast_sum]
  push_cast
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => term i))
    (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = 4*(r:ℝ) * (exp h * exp (3*(r:ℝ))) := by ring
    _ ≤ exp (4*(r:ℝ)) * (exp h * exp (3*(r:ℝ))) := by
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (4*(r:ℝ))]) (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add]
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg r)]

#print axioms tag_count
#print axioms tag_cost
end
end FourSelmer.Replace
