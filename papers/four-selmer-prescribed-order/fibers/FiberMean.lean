import FixedSide
open Finset FourSelmer.Signs FourSelmer.Sample
noncomputable section
namespace FourSelmer.Fibers
variable {I J : Type} {D : Finset J}
  {x : I → J → Row} {t : I → J → ℕ} {h : ℕ} {C : ℝ}

def mass (D : Finset J) (_ : ↥D) : ℝ := (D.card:ℝ)⁻¹
lemma mass_sum (D : Finset J) : ∑ i, mass D i ≤ 1 := by
  by_cases he : D.card = 0
  · simp [mass,he]
  · simp [mass,mul_inv_cancel₀ (by exact_mod_cast he : (D.card:ℝ) ≠ 0)]

theorem fiber_mean {i : I} (hv : ∀ u : ℕ → ℕ → ℂ, (∀ r n, ‖u r n‖ ≤ 1) →
    ‖∑ j ∈ D, fixedTest x t h u i j‖ ≤ C)
    (u : ℕ → ℕ → ℂ) (hu : ∀ r n, ‖u r n‖ ≤ 1) :
    ‖(∑ j : ↥D, (mass D j:ℂ)*u (x i j).r (2^(x i j).j)) -
      ∑ j : ↥D, (mass D j:ℂ)*target h (t i j) u‖ ≤ C / D.card := by
  unfold mass
  rw [←mul_sum,←mul_sum,←mul_sub,←sum_sub_distrib]
  change ‖_ * ∑ j : ↥D, fixedTest x t h u i j‖ ≤ _
  rw [Finset.sum_coe_sort D (fixedTest x t h u i),norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (D.card:ℝ)⁻¹),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hv u hu) (by positivity)

#print axioms fiber_mean
end FourSelmer.Fibers
