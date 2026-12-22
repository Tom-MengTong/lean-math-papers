import Window

/-! The denominator omission, before the dual phase is chosen.
Each row may have its own denominator, fixed while q varies. -/
open Real Finset
namespace FourSelmer.Replace
noncomputable section
variable {P : Type} {Q : Finset ℕ} {h : ℕ}

/-- The actual window supplies both estimates used below. -/
def highPrimes (h : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ q ∈ Q, Nat.Prime q ∧ exp (79*(h:ℝ)) ≤ q

theorem window_high {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (hh : 1 ≤ h) :
    highPrimes h (window A h) := by
  intro q hq
  obtain ⟨hp,hq',_⟩ := (mem_primePool A _ _ q).mp hq
  exact ⟨hp,(lower_endpoint hh).1.trans hq'.le⟩

/-- The margin of one unit in the exponent absorbs the fixed factor
in the manuscript's O(exp(160 h²)) bound. -/
theorem omitted_card (H : highPrimes h Q) (hh : 1 ≤ h)
    {z : ℕ} (hz : 0 < z) (hu : (z:ℝ) ≤ exp (161*(h:ℝ)^2)) :
    (zeros Q z).card ≤ 3*h := by
  let Z := zeros Q z
  have hs : Z ⊆ z.primeFactors := fun q hq => Nat.mem_primeFactors.mpr
    ⟨(H q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2,hz.ne'⟩
  have hprod : ∏ q ∈ Z, q ≤ z := Nat.le_of_dvd hz
    ((prod_dvd_prod_of_subset Z z.primeFactors id hs).trans (Nat.prod_primeFactors_dvd z))
  have he : exp ((Z.card:ℝ)*(79*h)) ≤ exp (161*(h:ℝ)^2) := by
    rw [exp_nat_mul]
    calc
      _ = ∏ _ ∈ Z, exp (79*(h:ℝ)) := (prod_const _).symm
      _ ≤ ∏ q ∈ Z, (q:ℝ) := prod_le_prod₀ (fun _ _ => (exp_pos _).le)
        fun q hq => (H q (mem_filter.mp hq).1).2
      _ ≤ (z:ℝ) := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr hprod
      _ ≤ _ := hu
  have hc := exp_le_exp.mp he
  have ht : 0 < (h:ℝ) := by exact_mod_cast hh
  have hn : (Z.card:ℝ) ≤ 3*h := by
    apply le_of_mul_le_mul_right _ ht
    nlinarith
  exact_mod_cast hn

def omitted (S : Finset P) (z : P → ℕ) (q : ℕ) : ℝ :=
  ∑ p ∈ S, if q ∣ z p then 1 else 0

theorem omitted_sum (H : highPrimes h Q) (hh : 1 ≤ h)
    {S : Finset P} {z : P → ℕ}
    (hz : ∀ p ∈ S, 0 < z p ∧ (z p : ℝ) ≤ exp (161*(h:ℝ)^2)) :
    ∑ q ∈ Q, omitted S z q ≤ (S.card:ℝ)*(3*h) := by
  unfold omitted
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ S, (3:ℝ)*h) (sum_le_sum fun p hp => ?_) (by simp)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast omitted_card H hh (hz p hp).1 (hz p hp).2

theorem omitted_cost (H : Statistics h Q) (hQ : highPrimes h Q) (hh : 1 ≤ h)
    {S : Finset P} {z : P → ℕ} {Y : ℝ} (hs : (S.card:ℝ) ≤ Y)
    (hz : ∀ p ∈ S, 0 < z p ∧ (z p : ℝ) ≤ exp (161*(h:ℝ)^2)) :
    ∑ q ∈ Q, omitted S z q ≤ (Q.card:ℝ) * (Y * exp (-17*(h:ℝ))) := by
  have hu : 3*(h:ℝ) ≤ (Q.card:ℝ) * exp (-17*(h:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right H.large (exp_pos _).le)
    rw [← exp_add]
    linarith [add_one_le_exp (78*(h:ℝ)+ -17*(h:ℝ)),Nat.cast_nonneg (α:=ℝ) h]
  have hy := (Nat.cast_nonneg _).trans hs
  refine (omitted_sum hQ hh hz).trans ?_
  rw [mul_left_comm (Q.card:ℝ) Y]
  exact mul_le_mul hs hu (by positivity) hy

#print axioms omitted_card
#print axioms omitted_cost
end
end FourSelmer.Replace
