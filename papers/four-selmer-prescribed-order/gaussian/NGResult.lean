import ArithmeticOrder
import NGControl

/-! A simultaneous quantitative statement. The density is evaluated
at 2m, except for the separate estimate with the empirical shift. -/
open Real Filter FourSelmer.Flip FourSelmer.Sample
noncomputable section
namespace FourSelmer.Gaussian

lemma limits_le_one (f : ℕ → ℚ) (hf : ∀ n, 1/4 ≤ (f n:ℝ)) (h : f 0 = 1) :
    prodLimit f ≤ 1 := by
  have b : BddBelow (Set.range fun n => (f n:ℝ)) := by
    refine ⟨1/4,?_⟩
    rintro _ ⟨n,rfl⟩
    exact hf n
  simpa only [prodLimit,h,Rat.cast_one] using (ciInf_le b 0)

lemma rho_est : 1/4 ≤ rho ∧ rho ≤ 4 := by
  have l := E_bounds.2.1
  have t := D_bounds.2.1
  have u := limits_le_one E E_bounds.1 (by simp [E])
  have v := limits_le_one D D_bounds.1 (by simp [D])
  have h : 0 < prodLimit E := by linarith
  rw [rho,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith

variable {I : Type} [Fintype I]

def orderMass (m : ℕ) (a : I → ℝ) (x : I → Row) :=
  ∑ i, if (x i).order = 4^(m+1) then a i else 0

structure Result (A : ℝ) (h m : ℕ) (a : I → ℝ) (x : I → Row) (S : ℝ) : Prop where
  positive : 0 < orderMass m a x
  main : |orderMass m a x - 2*density h (2*m)| ≤ cost A*rate h*density h (2*m)
  shifted : |orderMass m a x - 2*S| ≤ (cost A+2)*scale h*density h (2*m)
  summable : Summable (fun j => |hist m a x j/orderMass m a x - mu j|)
  conditional : (∑' j, |hist m a x j/orderMass m a x - mu j|) ≤ 2*cap A*scale h
  elementary : |rankMass m a x/orderMass m a x - rho/2| ≤ 2*cap A*scale h
  rank : |rankMass m a x - rho*density h (2*m)| ≤ 8*cost A*rate h*density h (2*m)

lemma rank_error {A : ℝ} {h : ℕ} (H : Accurate A h) {s z r : ℝ}
    (hs : 0 < s) (hz : 0 < z) (hm : |s-2*z| ≤ cost A*rate h*z)
    (he : |r/s-rho/2| ≤ 2*cap A*scale h) :
    |r-rho*z| ≤ 8*cost A*rate h*z := by
  have ht : s ≤ 3*z := by
    linarith only [(abs_le.mp hm).2,mul_le_mul_of_nonneg_right H.small hz.le]
  have p := mul_le_mul (cap_le H.nna) H.sc H.sp.le (cost_pos H.nna).le
  have a := mul_le_mul he ht hs.le (mul_nonneg
    (mul_nonneg (by norm_num) (cap_pos H.nna).le) H.sp.le)
  have b := mul_le_mul_of_nonneg_right p hz.le
  have c := mul_le_mul (show rho/2 ≤ 2 by linarith [rho_est.2]) hm (abs_nonneg _) (by norm_num)
  rw [show r-rho*z=(r/s-rho/2)*s + (rho/2)*(s-2*z) by field_simp;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (by linarith [rho_est.1] : 0 ≤ rho/2)]
  linarith only [a,b,c]

#print axioms rho_est
#print axioms rank_error
end FourSelmer.Gaussian
