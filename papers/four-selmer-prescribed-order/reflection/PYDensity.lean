import PYAll
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The even share tends to one half. The choice of ordering may
depend on the height. -/
noncomputable section
open Finset Filter Real Topology FourSelmer.Sieve FourSelmer.Walk
namespace FourSelmer.Reflection

variable {B : ℕ} {g : ℤ → Path}

def evens (g : ℤ → Path) (sf : Bool) (H : ℕ) :=
  (points sf H).filter fun d => (g d 0 : ZMod 2) = 0

theorem identity (g : ℤ → Path) (sf : Bool) (H : ℕ) :
    ∑ m ∈ points sf H, signAt g m =
      2*((evens g sf H).card:ℝ) - (points sf H).card := by
  have e (d : ℤ) : signAt g d = 2 * (if (g d 0 : ZMod 2) = 0 then (1:ℝ) else 0) - 1 := by
    by_cases t : (g d 0 : ZMod 2) = 0 <;> norm_num [signAt,bit,t]
  simp only [e,sum_sub_distrib,← Finset.mul_sum,←sum_filter,sum_const,nsmul_eq_mul,
    mul_one,evens]

theorem discrepancy (L : Level B) (r : Reverses B g) (w : TwistInvariant g)
    (sf : Bool) (H : ℕ) :
    |2*((evens g sf H).card:ℝ) - (points sf H).card| ≤
      costB B * √(H:ℝ) * multiplier sf H := by
  rw [←identity]
  exact signed_count L r w sf H

lemma normalize {x m c y : ℝ} (hy : 0 < y) (hm : y/2 ≤ m)
    (h : |2*x-m| ≤ c * √y * (1 + log y)) :
    |x / m - 1/2| ≤ c*((√y)⁻¹ + log y / √y) := by
  have p : 0 < m := (half_pos hy).trans_le hm
  have t : 0 < √y := Real.sqrt_pos.mpr hy
  calc
    _ = |2*x-m| / (2*m) := by
      rw [show x/m-1/2 = (2*x-m)/(2*m) by field_simp,abs_div,abs_of_pos (mul_pos two_pos p)]
    _ ≤ |2*x-m| / y := div_le_div_of_nonneg_left (abs_nonneg _) hy (by linarith)
    _ ≤ (c * √y * (1 + log y)) / y := div_le_div_of_nonneg_right h hy.le
    _ = (c * √y * (1 + log y)) / (√y)^2 := by rw [Real.sq_sqrt hy.le]
    _ = _ := by field_simp

lemma total_lower (sf : Bool) (H : ℕ) : (H:ℝ)/2 ≤ (points sf H).card := by
  rw [card_eq]
  cases sf
  · change _ ≤ ((signedBox H).card:ℝ)
    rw [signed_card]
    push_cast
    linarith [(Nat.cast_nonneg (α:=ℝ) H)]
  exact (size_sf H).1

lemma vanish (c : ℝ) :
    Tendsto (fun H : ℕ => c*((√(H:ℝ))⁻¹ + log H / √(H:ℝ))) atTop (𝓝 0) := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have a := (Real.tendsto_sqrt_atTop.comp t).inv_tendsto_atTop
  have b := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp t
  simpa only [Function.comp_def,Pi.inv_apply,Real.sqrt_eq_rpow,zero_add,mul_zero] using
    (tendsto_const_nhds (x:=c)).mul (a.add b)

theorem density (L : Level B) (r : Reverses B g) (w : TwistInvariant g) (sf : ℕ → Bool) :
    Tendsto (fun H : ℕ => ((evens g (sf H) H).card:ℝ)/(points (sf H) H).card)
      atTop (𝓝 (1/2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ (vanish (costB B))
  filter_upwards [eventually_ge_atTop 1] with H h
  have v : 1 ≤ (H:ℝ) := by exact_mod_cast h
  rw [Real.norm_eq_abs]
  apply normalize (zero_lt_one.trans_le v) (total_lower _ _)
  refine (discrepancy L r w _ _).trans ?_
  have e : 0 ≤ costB B := by unfold costB; positivity
  exact mul_le_mul_of_nonneg_left
    (by cases sf H <;> simp [multiplier,Real.log_nonneg v]) (by positivity)

#print axioms discrepancy
#print axioms density
end FourSelmer.Reflection
