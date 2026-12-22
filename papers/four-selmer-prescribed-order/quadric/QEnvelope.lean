import QWeyl
import QIncrement
/-! Simultaneous size and first-difference estimates on a sharp interval.
The hypotheses are scalar inequalities on a single coefficient. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
variable {P n : ℕ} {T b θ r x : ℝ}

structure Envelope (P n : ℕ) (r b T x : ℝ) : Prop where
  large : 0 < P
  start : |r| ≤ 2*P
  length : n ≤ 5*P
  t : 1 ≤ T
  gain : T ≤ 1+|b| *P^2
  width : |b| *P ≤ x
  min : T ≤ x*P

namespace Envelope
variable (g : Envelope P n r b T x)
include g

lemma xpos : 0 ≤ x := le_trans (by positivity) g.width

lemma amp_pos' : 0 < amp P T := amp_pos g.large (by linarith [g.t])

lemma absorb : 1 ≤ amp P T * x := by
  have ht : 0 < T := by linarith [g.t]
  have he : √T ≤ T := by nlinarith [g.t,sq_sqrt ht.le]
  rw [amp,div_mul_eq_mul_div,one_le_div (sqrt_pos.2 ht)]
  refine (he.trans g.min).trans ?_
  have h := L_one g.large
  have h0 := g.xpos
  rw [mul_comm x]
  exact mul_le_mul_of_nonneg_right
    ((show (P:ℝ) ≤ 32*P by linarith [Nat.cast_nonneg (α:=ℝ) P]).trans
      (le_mul_of_one_le_right (by positivity) h)) h0

theorem size (θ : ℝ) : ‖pulse b θ r n‖ ≤ amp P T * (1+x) :=
  (weyl g.large g.length (zero_lt_one.trans_le g.t) g.gain).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl g.width) g.amp_pos'.le)

theorem decay (θ : ℝ) :
    ‖pulse b θ r n‖ * |remZ θ| ≤ 51 * (amp P T * (1+x))*x := by
  have h := step_bound (θ:=θ) g.large g.start g.length
    (b:=b) (V:=amp P T*(1+x)) (fun j hj => (show Envelope P j r b T x from
      {g with length := hj.trans g.length}).size _)
  have h0 := g.xpos
  have h1 := g.amp_pos'
  have hh : 1 ≤ amp P T*(1+x)*x := g.absorb.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h1.le (by linarith)) h0)
  linarith [mul_le_mul_of_nonneg_left g.width
    (show 0 ≤ amp P T*(1+x) by positivity)]

#print axioms decay
end Envelope
end
end FourSelmer.Arc
