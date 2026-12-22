import ORConvert
open Finset Real Filter FourSelmer.Flip FourSelmer.Signs FourSelmer.Sample FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.GivenRank

variable {h m : ℕ} {A : ℝ}

def constant (A : ℝ) := shiftCost A + 3

lemma rel (H : Large h) (hx : centralOrder A h m) :
    saving h (goal A) * h ≤ density h (2*m) := by
  rw [goal,saving_succ H.pos]
  exact density_lower H hx

lemma order_mass {g p : ℝ} (H : Large h) (hx : centralOrder A h m)
    (e : |p-g| ≤ 3*saving h (goal A))
    (v : |g-density h (2*m)| ≤ shiftCost A*rate h*density h (2*m)) :
    |p-density h (2*m)| ≤ constant A*rate h*density h (2*m) := by
  have b := (below_scale H hx).trans
    (mul_le_mul_of_nonneg_right H.sc (density_pos H.pos (2*m)).le)
  refine (abs_sub_le _ _ _).trans ((add_le_add e v).trans ?_)
  unfold constant
  linarith

lemma normalized {g p q k s z : ℝ} (hp : 0 < p) (hh : 0 < h)
    (hk : k ∈ Set.Icc (0:ℝ) 1) (a : |p-g| ≤ 3*s) (b : |q-g*k| ≤ 3*s)
    (c : s*h ≤ z) (d : z ≤ 2*p) : |q/p-k| ≤ 12/h := by
  have h0 : 0 < (h:ℝ) := by exact_mod_cast hh
  have t : |(p-g)*k| ≤ 3*s := by
    rw [abs_mul,abs_of_nonneg hk.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hk.2).trans a
  have u : |q-k*p| ≤ 6*s := by
    rw [show q-k*p=(q-g*k)-(p-g)*k by ring]
    exact (abs_sub _ _).trans ((add_le_add b t).trans_eq (by ring))
  rw [show q/p-k=(q-k*p)/p by field_simp,abs_div,abs_of_pos hp,div_le_div_iff₀ hp h0]
  linarith only [mul_le_mul_of_nonneg_right u h0.le,c,d]

structure Setup (A : ℝ) (h : ℕ) : Prop where
  small : 2*constant A*rate h ≤ 1
  decay : ∀ k : ℕ, h ≤ k → ((2:ℝ)⁻¹)^k ≤ 1/(h:ℝ)

lemma setup (A : ℝ) : ∀ᶠ h : ℕ in atTop, Setup A h := by
  filter_upwards [rate_small (2*constant A),rapid 1] with h w e
  exact ⟨w,fun k hk => by simpa [saving] using e k (.inr hk)⟩

lemma at_zero {r : ℕ} (G : Setup A h) (hr : h ≤ r) (even : r%2=0) :
    |kernel r {0} - rho| ≤ 4/3*(1/(h:ℝ)) := by
  have e := (Central.zero_compare r).trans
    (mul_le_mul_of_nonneg_left (G.decay r hr) (by norm_num))
  simpa [kernel,even] using e

#print axioms normalized
#print axioms at_zero
end FourSelmer.GivenRank
