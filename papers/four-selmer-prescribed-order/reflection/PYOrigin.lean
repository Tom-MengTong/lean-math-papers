import NRTransfer

/-! Recover the strict-cutoff origin count from an exact balance of
the parity weights. The balance is a finite statement, independent
of either height. -/
noncomputable section
open Filter Topology Finset FourSelmer.Flip FourSelmer.Walk FourSelmer.Sieve FourSelmer.Natural
namespace FourSelmer.Reflection
open Change

theorem recover {g : ℤ → Path} (h : OriginTest (sample (points false) g)) : Qualitative g := by
  have w := (tendsto_const_nhds (x:=(1:ℝ))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [add_zero] at w
  have a := (show Tendsto (fun N => sample (points false) g N {nullPath}) atTop
    (𝓝 (mu 0)) from h).div w one_ne_zero
  rw [div_one] at a
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  exact (div_eq_iff (show (1:ℝ)+1/(n:ℝ) ≠ 0 by positivity)).mpr (first_shift g p)

variable {b : Parity} {B : ℕ} {c : ℝ} {g : ℤ → Path}

theorem origin_of_balance (L : Level B) (d : ∀ k, k ≠ 0 → Antitone (g k))
    (w : TwistInvariant g) (hc : 0 < c) (s : Conditional B b (g ∘ value) c)
    (t : ratio B b = 1/2) : Qualitative g := by
  apply recover
  have h := near_limit (both L d w s hc false) (half_pos (half_pos hc)) {nullPath}
  rw [blend,t,origin,origin,show
    1/2*parityLaw 0 0+(1-1/2)*parityLaw 1 0=mu 0 by norm_num [parityLaw];ring] at h
  exact h

theorem positive_atom (v : Bool) :
    0 < branch v.toNat {fun _ => v.toNat} := by
  have b : v.toNat ≤ 1 := by cases v <;> decide
  have r : 0 < rho := by linarith [Gaussian.rho_est.1]
  rw [branch,event_point,firstMass,rigid b,mul_one]
  change 0 < parityLaw v.toNat v.toNat
  cases v <;> norm_num [parityLaw,mu,D,Finset.prod_range_succ] <;> positivity

theorem witness {α : Type} {s : ℕ → Finset α} {f : α → Path}
    {v : Bool} (h : OnCell s f v.toNat c) (hc : 0 < c) (a : ∀ Y, ∀ x ∈ s Y, Antitone (f x)) :
    ∃ Y, ∃ x ∈ s Y, f x 0 = v.toNat := by
  classical
  let U : Set Path := {fun _ => v.toNat}
  have t := ((speed_zero hc).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (Iio_mem_nhds (positive_atom v))
  obtain ⟨Y,y,z⟩ := (h.and t).exists
  by_contra! q
  have e : Walk.count (s Y) f U = 0 := by
    apply sum_eq_zero
    intro x hx
    apply ite_eq_right
    intro g
    exact q Y x hx (congrFun (show f x = fun _ => v.toNat from g) 0)
  have u := (local_event (b:=v.toNat) (a Y) U).trans y
  rw [e,zero_div,zero_sub,abs_neg,abs_of_pos (positive_atom v)] at u
  exact z.not_ge u

#print axioms origin_of_balance
#print axioms witness
end FourSelmer.Reflection
