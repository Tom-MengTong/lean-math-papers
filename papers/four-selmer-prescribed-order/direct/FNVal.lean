import Mathlib.NumberTheory.Padics.PadicNumbers

/-! Valuation at good places, including 2. We only need the two root
distances from the coordinate in question to be units. -/
namespace FourSelmer.Local
variable {p : ℕ} [Fact p.Prime] {x y z a b c t U V : ℚ_[p]}

lemma neg_val (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  have h := congrArg Padic.valuation (neg_sq x)
  simp only [Padic.valuation_pow,Nat.cast_ofNat] at h
  omega

lemma unique_min (e : x.valuation < y.valuation) (hx : x ≠ 0) :
    x+y ≠ 0 ∧ (x+y).valuation = x.valuation := by
  have n : x+y ≠ 0 := fun h => e.ne (by rw [eq_neg_of_add_eq_zero_left h,neg_val])
  have a := Padic.le_valuation_add n
  have b := Padic.le_valuation_add (show (x+y) + -y ≠ 0 by simpa)
  rw [neg_val,add_neg_cancel_right] at b
  exact ⟨n,by omega⟩

lemma level (hx : x ≠ 0) (hu : U ≠ 0) (hv : U.valuation = 0)
    (ht : t ≠ 0) (h : x.valuation % 2 = 1) :
    x + U*t^2 ≠ 0 ∧ (x + U*t^2).valuation = min x.valuation (2*t.valuation) := by
  have e : (U*t^2).valuation = 2*t.valuation := by
    rw [Padic.valuation_mul hu (pow_ne_zero _ ht),hv,zero_add,Padic.valuation_pow]
    norm_num
  by_cases g : x.valuation < (U*t^2).valuation
  · rw [min_eq_left (by omega : x.valuation ≤ 2*t.valuation)]
    exact unique_min g hx
  · rw [min_eq_right (by omega : 2*t.valuation ≤ x.valuation),add_comm,←e]
    exact unique_min (by omega) (mul_ne_zero hu (pow_ne_zero _ ht))

lemma same_parity (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : U ≠ 0) (hv : V ≠ 0) (hu' : U.valuation = 0) (hv' : V.valuation = 0)
    (e : b*y^2 = a*x^2+U*t^2) (f : c*z^2 = a*x^2+V*t^2)
    (proper : x = 0 → y = 0 → z = 0 → t = 0 → False)
    (h : a.valuation % 2 = 1) : b.valuation % 2 = c.valuation % 2 := by
  have main : b*y^2 ≠ 0 ∧ c*z^2 ≠ 0 ∧ (b*y^2).valuation = (c*z^2).valuation := by
    by_cases ht : t = 0
    · simp only [ht,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at e f
      have hx : x ≠ 0 := by
        intro h0
        simp [h0,hb,hc] at e f
        exact proper h0 e f ht
      rw [e,f]
      exact ⟨mul_ne_zero ha (pow_ne_zero _ hx),mul_ne_zero ha (pow_ne_zero _ hx),rfl⟩
    rw [e,f]
    by_cases hx : x = 0
    · simp only [hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
      have ht' := pow_ne_zero 2 ht
      refine ⟨mul_ne_zero hu ht',mul_ne_zero hv ht',?_⟩
      rw [Padic.valuation_mul hu ht',Padic.valuation_mul hv ht',hu',hv']
    have g : (a*x^2).valuation % 2 = 1 := by
      rw [Padic.valuation_mul ha (pow_ne_zero _ hx),Padic.valuation_pow,Nat.cast_ofNat]
      omega
    have u := level (mul_ne_zero ha (pow_ne_zero _ hx)) hu hu' ht g
    have v := level (mul_ne_zero ha (pow_ne_zero _ hx)) hv hv' ht g
    exact ⟨u.1,v.1,u.2.trans v.2.symm⟩
  obtain ⟨hy,hz,r⟩ := main
  rw [Padic.valuation_mul hb (mul_ne_zero_iff.mp hy).2,
      Padic.valuation_mul hc (mul_ne_zero_iff.mp hz).2,Padic.valuation_pow,Padic.valuation_pow,
      Nat.cast_ofNat] at r
  omega

#print axioms same_parity
end FourSelmer.Local
