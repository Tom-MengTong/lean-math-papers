import PYCounts
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Add square multiples, retaining an explicit error at every integer height. -/
noncomputable section
open Finset Real FourSelmer.Sieve FourSelmer.Change FourSelmer.Walk
namespace FourSelmer.Reflection

variable {B : ℕ} {g : ℤ → Path}

lemma root_div (H : ℕ) {u : ℕ} (p : 0<u) :
    √((H/u^2:ℕ):ℝ) ≤ √(H:ℝ) * (u:ℝ)⁻¹ := by
  have t : ((H/u^2:ℕ):ℝ) ≤ (H:ℝ)/(u:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self H (u^2)
  have m := Real.sqrt_le_sqrt t
  rw [Real.sqrt_div (Nat.cast_nonneg H),Real.sqrt_sq (Nat.cast_nonneg u),div_eq_mul_inv] at m
  exact m

lemma cap (H : ℕ) : ∑ u ∈ box H.sqrt, (u:ℝ)⁻¹ ≤ 1 + log H := by
  have z : ∑ u ∈ box H, (u:ℝ)⁻¹ ≤ 1 + log H := by
    simpa only [box,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log H
  exact (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.sqrt_le_self H)) (fun _ _ _ => by positivity)).trans z

theorem full (L : Level B) (r : Reverses B g) (w : TwistInvariant g) (H : ℕ) :
    |∑ s ∈ signedBox H, signAt g (value s)| ≤ costB B * √(H:ℝ) * (1 + log H) := by
  have z : 0 ≤ costB B := by unfold costB;positivity
  rw [sum_all H (fun s => signAt g (value s))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap H) (by positivity : 0 ≤ costB B * √(H:ℝ)))
  rw [mul_sum]
  refine sum_le_sum (fun u t => ?_)
  have p := (box_mem.mp t).1
  have j : ∑ s ∈ sfBox (H/u^2), signAt g (value (stretch u s)) =
      ∑ s ∈ sfBox (H/u^2), signAt g (value s) := by
    refine sum_congr rfl (fun s v => ?_)
    have eq : g (value (stretch u s)) = g (value s) :=
      invariant_signed w u p s (sf_mem.mp v).1.1
    rw [signAt,signAt,bit,bit,eq]
  rw [j,mul_assoc]
  exact (free L r _).trans (mul_le_mul_of_nonneg_left (root_div H p) z)

def multiplier (sf : Bool) (H : ℕ) : ℝ := if sf then 1 else 1 + log H

theorem signed_count (L : Level B) (r : Reverses B g) (w : TwistInvariant g)
    (sf : Bool) (H : ℕ) :
    |∑ m ∈ points sf H, signAt g m| ≤ costB B * √(H:ℝ) * multiplier sf H := by
  rw [←pair_sum]
  cases sf
  · exact full L r w H
  simpa only [pairs,multiplier,ite_true,mul_one] using free L r H

#print axioms signed_count
end FourSelmer.Reflection
