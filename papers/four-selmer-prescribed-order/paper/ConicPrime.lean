import ConicPhase
import ConicDetect
import OddKloosterman

/-! Prime modulus and nonconstant frequency in the box lemma. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem split_multiplier (A b a c v : ZMod p) :
    multiplier A b a c v =
      ZMod.stdAddChar (-b*v) * (twist v a * twist (-v*A) c) := by
  unfold multiplier twist
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem combine_phase {K : Type} [Field K] (h2 : (2:K) ≠ 0)
    {A v : K} (hA : A ≠ 0) (hv : v ≠ 0) (a b c : K) :
    -b*v + ((c^2/A-a^2)/4)*v⁻¹ =
      -b*v + (-(a^2/(4*v)) + -(c^2/(4*(-v*A)))) := by
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  field_simp
  ring

theorem prime_identity (hp : p ≠ 2) (h2 : (2:ZMod p) ≠ 0)
    {A : ZMod p} (hA : A ≠ 0) (b a c : ZMod p) (hne : a ≠ 0 ∨ c ≠ 0) :
    (p:ℂ) * transform A b a c =
      (G (1 : ZMod p) * G (-A)) * unitSum (-b) ((c^2/A-a^2)/4) := by
  rw [detect,sum_units _ (zero_multiplier A b a c hne),unitSum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hv : (v:ZMod p) ≠ 0 := v.ne_zero
  have he : phase (-b) ((c^2/A-a^2)/4) v =
      -b*(v:ZMod p) + (-(a^2/(4*v)) + -(c^2/(4*(-(v:ZMod p)*A)))) := by
    rw [phase,← ZMod.inv_coe_unit]
    exact combine_phase h2 hA hv a b c
  rw [split_multiplier,complete_square h2 hv,complete_square h2 (mul_ne_zero
    (neg_ne_zero.mpr hv) hA),← gauss_pair hp hA hv,he]
  simp only [AddChar.map_add_eq_mul]
  ring

theorem prime_estimate (ho : Odd p) {A b a c : ZMod p} (hA : A ≠ 0) (hb : b ≠ 0)
    (hne : a ≠ 0 ∨ c ≠ 0) :
    ‖transform A b a c‖ ≤ 2 * Real.sqrt p := by
  have hp : p.Prime := Fact.out
  have h2 : (2:ZMod p) ≠ 0 := by
    have hu : IsUnit ((2:ℕ):ZMod p) :=
      (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr ho)
    simpa using hu.ne_zero
  have hn : p ≠ 2 := by intro e; rw [e] at ho; exact (by decide : ¬Odd 2) ho
  have hcard : p.divisors.card = 2 := by
    rw [hp.divisors]
    simp [Ne.symm hp.ne_one]
  have hk := odd_kloosterman p ho (-b) ((c^2/A-a^2)/4)
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hb))
  rw [hcard,Nat.cast_ofNat] at hk
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ‖(p:ℂ) * transform A b a c‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = _ := congrArg norm (prime_identity hn h2 hA b a c hne)
    _ ≤ (Real.sqrt p * Real.sqrt p) * (2 * Real.sqrt p) := by
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (gauss_norm h2 (one_ne_zero : (1:ZMod p) ≠ 0))
        (gauss_norm h2 (neg_ne_zero.mpr hA)) (norm_nonneg _) (by positivity))
        hk (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.mul_self_sqrt hpos.le]

#print axioms prime_identity
#print axioms prime_estimate
end
end FourSelmer.Conic
