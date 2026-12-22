import NSPlane

/-! Normalizing a rare event. Keeping the *model* denominator in the
error estimate avoids a second loss when the mass is perturbed. -/
open Real Finset FourSelmer.Flip FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

theorem change {a b c p E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : E < p) (hb : |b-p| ≤ E) (hc : |a-c| ≤ E) :
    0 < b ∧ |a/b-c/p| ≤ 2*E/p := by
  have b0 : 0 < b := by linarith only [hp,(abs_le.mp hb).1]
  have p0 : 0 < p := lt_of_le_of_lt ((abs_nonneg _).trans hb) hp
  have d : |a/b| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha b0.le),div_le_iff₀ b0,one_mul]
    exact hab
  have l : |a/b*(p-b)| ≤ E := by
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) d).trans hb
  refine ⟨b0,?_⟩
  rw [show a/b-c/p=(a/b*(p-b)+(a-c))/p by field_simp;ring,
    abs_div,abs_of_pos p0]
  exact div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans ((add_le_add l hc).trans_eq (by ring))) p0.le

def risk (m : ℕ) (E : ℝ) := (2:ℝ)^(m*(m-1)) * E

lemma lower (m : ℕ) : q^(m*(m-1))/8 ≤ prefactor m * normal m := by
  have g := mul_le_mul_of_nonneg_right rho_est.1 (by positivity : 0 ≤ q^(m*(m-1)))
  exact (show q^(m*(m-1))/8 ≤ prefactor m by unfold prefactor;linarith).trans
    (le_mul_of_one_le_right (factor_pos _).le (norm_bounds _).1)

lemma cancel_risk (m : ℕ) (E : ℝ) : risk m E * q^(m*(m-1)) = E := by
  rw [risk,inv_pow];field_simp

lemma small {m : ℕ} {E : ℝ} (h : risk m E ≤ q^(m^2)/1024) :
    E < prefactor m * normal m := by
  have r : q^(m^2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have e : risk m E < 1/8 := by linarith
  refine lt_of_lt_of_le ?_ (lower m)
  calc
    E = risk m E * q^(m*(m-1)) := (cancel_risk _ _).symm
    _ < 1/8 * q^(m*(m-1)) := mul_lt_mul_of_pos_right e (by positivity)
    _ = _ := by ring

lemma amplify (m : ℕ) {E : ℝ} (he : 0 ≤ E) :
    2*E/(prefactor m * normal m) ≤ 16*risk m E := by
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (lower m)).trans_eq ?_
  rw [div_eq_iff (by positivity)]
  linarith only [cancel_risk m E]

#print axioms change
#print axioms small
#print axioms amplify
end FourSelmer.Natural
