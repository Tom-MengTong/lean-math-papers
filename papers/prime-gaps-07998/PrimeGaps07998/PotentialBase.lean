import PrimeGaps07998.MertensHeight

/-! Secants for the two discrete sieve potentials. All inequalities will be
finite differences, including the steps that cross an integer knot. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Envelope

def C : ℝ := 361/100
def cutoff : ℝ := 121/40

theorem power_lower {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (k : ℕ) :
    (y-x)*(k+1:ℝ)*x^k ≤ y^(k+1)-x^(k+1) := by
  have hy := hx.trans h
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have hp := sub_nonneg.mpr h
    have h₁ := mul_le_mul_of_nonneg_left ih hx
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h (k+1)) hp
    rw [pow_succ y (k+1),pow_succ x (k+1)]
    rw [pow_succ x k] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

/-- A constant slope on each piece suffices. At a knot the potential may jump down. -/
theorem glue {a b c w : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hc : g c ≤ f c)
    (h₁ : ∀ r t, a ≤ r → r ≤ t → t ≤ b → t ≤ c → (t-r)*w ≤ f r-f t)
    (h₂ : ∀ r t, a ≤ r → r ≤ t → t ≤ b → c ≤ r → (t-r)*w ≤ g r-g t) :
    (b-a)*w ≤ (if a < c then f a else g a) - (if b < c then f b else g b) := by
  by_cases ha : a < c
  · rw [ite_eq_left ha]
    by_cases hb : b < c
    · rw [ite_eq_left hb]
      exact h₁ a b le_rfl hab le_rfl hb.le
    · rw [ite_eq_right hb]
      have hu := le_of_not_gt hb
      linarith only [h₁ a c le_rfl ha.le hu le_rfl,h₂ c b ha.le hu le_rfl le_rfl,hc]
  · rw [ite_eq_right ha,ite_eq_right (not_lt_of_ge ((le_of_not_gt ha).trans hab))]
    exact h₂ a b le_rfl hab le_rfl (le_of_not_gt ha)

end PrimeGaps.Envelope
