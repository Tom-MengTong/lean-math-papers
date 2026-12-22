import ConicPrime
import ConicCRT

/-! Both frequency cases, with integer frequencies and a variable
unit multiplier. The zero-frequency branch needs only a fibre count. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem at_most_two (hp : p ≠ 2) (d : ZMod p) :
    (univ.filter fun x : ZMod p => x^2 = d).card ≤ 2 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h : quadraticChar (ZMod p) d ≤ 1 := by
    by_cases hd : d = 0
    · rw [hd,quadraticChar_zero]; decide
    · rcases quadraticChar_dichotomy hd with h|h
      · rw [h]
      · rw [h]; decide
  rw [show (univ.filter fun x : ZMod p => x^2=d) =
      {x : ZMod p | x^2=d}.toFinset by ext; simp]
  have hn := quadraticChar_card_sqrts hc d
  omega

theorem trivial_estimate (hp : p ≠ 2) (A b a c : ZMod p) :
    ‖transform A b a c‖ ≤ 2*(p:ℝ) := by
  unfold transform
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  have hu (y : ZMod p) (hy : y ∈ univ) :
      ‖∑ x : ZMod p,
        if x^2-A*y^2=b then ZMod.stdAddChar (a*x+c*y) else 0‖ ≤ 2 := by
    simp only [sub_eq_iff_eq_add]
    rw [← sum_filter]
    refine (norm_sum_le _ _).trans ?_
    simp only [ZMod.stdAddChar_apply,Circle.norm_coe,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast at_most_two hp (b+A*y^2)
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm] using sum_le_sum hu

theorem box_prime (A b a c : ℤ) (t : ZMod p) :
    boxSum A b a c t = transform (A:ZMod p) b (t*a) (t*c) := by
  unfold boxSum transform
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [weight,mul_add,←mul_assoc]

def content (n : ℕ) (a c : ℤ) := n.gcd (a.natAbs.gcd c.natAbs)

theorem local_bound (ho : Odd p) (A b a c : ℤ)
    (hA : IsUnit (A:ZMod p)) (hb : IsUnit (b:ZMod p))
    (t : ZMod p) (ht : IsUnit t) :
    ‖boxSum A b a c t‖ ≤ (p.divisors.card:ℝ) *
      Real.sqrt ((p:ℝ) * content p a c) := by
  have hp : Nat.Prime p := Fact.out
  have hn : p ≠ 2 := by intro e; rw [e] at ho; exact (by decide : ¬Odd 2) ho
  have hd : p.divisors.card = 2 := by rw [hp.divisors]; simp [Ne.symm hp.ne_one]
  rw [hd,Nat.cast_ofNat,box_prime]
  by_cases h : p ∣ (a.natAbs.gcd c.natAbs)
  · have he : content p a c = p := Nat.gcd_eq_left h
    rw [he,Real.sqrt_mul_self (Nat.cast_nonneg _)]
    exact trivial_estimate hn _ _ _ _
  · have he : content p a c = 1 := (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one
    rw [he,Nat.cast_one,mul_one]
    apply prime_estimate ho hA.ne_zero hb.ne_zero
    by_contra! hzero
    have ha := (mul_eq_zero.mp hzero.1).resolve_left ht.ne_zero
    have hc := (mul_eq_zero.mp hzero.2).resolve_left ht.ne_zero
    exact h (Nat.dvd_gcd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha))
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc)))

#print axioms trivial_estimate
#print axioms local_bound
end
end FourSelmer.Conic
