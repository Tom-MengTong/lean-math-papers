import PrimeGaps07998.GammaSeries
import PrimeGaps07998.Resolvent

/-! The two resolvents have opposite shifts. For a test supported on
the positive axis only the forward value remains after inversion. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.PositiveSide
open Complex MeasureTheory Filter Set

def RightSided (k : ℝ → ℂ) := ∀ u, u ≤ 0 → k u = 0

theorem partial_fraction {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (poisson a t : ℂ) = res (2*a) 1 t + res (2*a) (-1) t := by
  have h : 0 < a^2+(t/2)^2 := by positivity
  have hn : (((a^2+(t/2)^2:ℝ)):ℂ) ≠ 0 := ofReal_ne_zero.mpr h.ne'
  have hl (b : ℝ) : ((2*a:ℝ):ℂ) + I*t*b ≠ 0 := by
    intro hh
    have he := congrArg Complex.re hh
    simp at he
    linarith
  rw [poisson,ofReal_div,res,res]
  have h1 := hl 1
  have h2 := hl (-1)
  rw [inv_add_inv h1 h2,div_eq_div_iff hn (mul_ne_zero h1 h2)]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem weight_poisson {a : ℝ} (ha : 0 < a) (k : ℝ → ℂ) :
    weighted k (poisson a) = (fun t => rt k t * res (2*a) 1 t) +
      fun t => rt k t * res (2*a) (-1) t := by
  funext t
  rw [weighted,partial_fraction ha,mul_add]
  rfl

theorem poisson_inv {k : ℝ → ℂ} (hk : Test k) (hr : RightSided k) {a : ℝ} (ha : 0 < a) :
    angular k (poisson a) = ∫ u : ℝ, k u * ↑(Real.exp (-(2*a)*u)) := by
  have h2 : 0 < 2*a := by positivity
  simp only [angular,weight_poisson ha,Pi.add_apply]
  rw [integral_add (res_integ hk h2 _) (res_integ hk h2 _),
    mul_add,resolvent hk h2,resolvent hk h2]
  have he : (∫ u in Ioi (0:ℝ), k (-1*u) * ↑(Real.exp (-(2*a)*u))) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    rw [hr _ (by simpa using (mem_Ioi.mp hu).le),zero_mul]
  rw [he,add_zero]
  simp_rw [one_mul]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [hr _ (not_lt.mp hu),zero_mul]

theorem gap_inv {k : ℝ → ℂ} (hk : Test k) (hr : RightSided k) {a : ℝ} (ha : 0 < a) :
    angular k (gap a) = -(∫ u : ℝ, k u * ↑(Real.exp (-(2*a)*u))) := by
  have h2 : 0 < 2*a := by positivity
  have hi : Integrable (weighted k (poisson a)) := by
    rw [weight_poisson ha]
    exact (res_integ hk h2 1).add (res_integ hk h2 (-1))
  have he : weighted k (gap a) =
      (fun t => rt k t * (poisson a 0:ℂ)) - weighted k (poisson a) := by
    funext t
    simp only [weighted,gap,Pi.sub_apply,ofReal_sub,mul_sub]
  rw [← poisson_inv hk hr ha,angular,he]
  simp only [Pi.sub_apply]
  rw [integral_sub (hk.rt_integ.mul_const _) hi,
    integral_mul_const,mul_sub,← mul_assoc,hk.inverse,hr _ le_rfl,zero_mul,zero_sub]
  rfl

end PrimeGaps.PositiveSide
