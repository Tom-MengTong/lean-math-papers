import NGResult

/-! The model for twists in natural integer order. The pure ranks on
the slice r + j = 2m can be written r = m+k and j = m-k. -/
open Real Finset FourSelmer.Flip FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

def weight (m k : ℕ) := q^(k^2) / ((D (m-k):ℝ) * (E k:ℝ))
def prefactor (m : ℕ) := rho/2 * q^(m*(m-1))
def normal (m : ℕ) := ∑ k ∈ range (m+1), weight m k

lemma e_upper (k : ℕ) : (E k:ℝ) ≤ 1 := by
  induction k with
  | zero => simp [E]
  | succ n ih =>
    rw [show (E (n+1):ℝ) = (E n:ℝ)*(1-(q^2)^(n+1)) by simp [E,prod_range_succ]]
    exact (mul_le_of_le_one_right (show 0 ≤ (E n:ℝ) by linarith [E_bounds.1 n])
      (sub_le_self _ (by positivity))).trans ih

lemma factor_pos (m : ℕ) : 0 < prefactor m := by
  have : 0 < rho := by linarith [rho_est.1]
  unfold prefactor; positivity

lemma w_bounds (m k : ℕ) :
    q^(k^2) ≤ weight m k ∧ weight m k ≤ 16*q^(k^2) := by
  have l := mul_le_mul (D_bounds.1 (m-k)) (E_bounds.1 k)
    (by norm_num) (by linarith [D_bounds.1 (m-k)])
  have u := mul_le_mul (d_upper (m-k)) (e_upper k) (by linarith [E_bounds.1 k]) zero_le_one
  have p : 0 < (D (m-k):ℝ) * (E k:ℝ) := by linarith
  constructor
  · rw [weight,le_div_iff₀ p]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · rw [weight,div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ q^(k^2))]

lemma w_pos (m k : ℕ) : 0 < weight m k :=
  lt_of_lt_of_le (by positivity) (w_bounds m k).1

lemma exponents {m k : ℕ} (hk : k ≤ m) :
    (m+k).choose 2+(m-k).choose 2 = m*(m-1)+k^2 := by
  by_cases h : 0 < m
  · suffices ((m+k).choose 2:ℝ)+((m-k).choose 2:ℝ) =
        (m:ℝ)*((m-1:ℕ):ℝ)+(k:ℝ)^2 by exact_mod_cast this
    rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub hk,Nat.cast_sub h]
    push_cast;ring
  · have a : m=0 := by omega
    have b : k=0 := by omega
    simp [a,b]

lemma slice {m k : ℕ} (hk : k ≤ m) :
    mu (m+k)*(law (m+k) (m-k):ℝ) = prefactor m * weight m k := by
  have p : 0 < (D (m+k):ℝ) := by linarith [D_bounds.1 (m+k)]
  rw [paper_kernel,ite_eq_left (by omega),show (m+k-(m-k))/2=k by omega,
    mu,prefactor,weight]
  push_cast
  calc
    _ = rho/2 * q^((m+k).choose 2+(m-k).choose 2) / ((D (m-k):ℝ) * (E k:ℝ)) := by
      rw [pow_add];field_simp
    _ = _ := by rw [exponents hk,pow_add];ring

#print axioms slice
#print axioms w_bounds
end FourSelmer.Natural
