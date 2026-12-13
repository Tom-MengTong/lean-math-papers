import PrimeGaps07998.JointSpectrum
import PrimeGaps07998.TupleCharge
import PrimeGaps07998.ComplexJump

/-!
# Signed floors with independent complex weights

The detector at each real endpoint is evaluated before the product fibers
are extended. The second spectral estimate uses conjugate coefficients,
with the same frequencies and the same truncation.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Ratios
open scoped ComplexConjugate

variable {A R U M Y Z B D C P : ℝ} {s : Finset ℕ} {a b : ℤ}
  {W : ℤ → ℂ} {V : ℕ → ℂ} {J : ℕ}

def floors (Y Z : ℝ) (W : ℤ → ℂ) (V : ℕ → ℂ) (a b : ℤ) (s : Finset ℕ) :=
  ∑ x ∈ Icc a b ×ˢ s, W x.1 * V x.2 * (Sharp.saw (Y/(x.1*x.2)) (Z/(x.1*x.2)):ℂ)

theorem floor_estimate (hp : 1 ≤ P) (hy : 0 < Y) (hz : 0 < Z) (hj : 0 < J)
    (hs : ∀ x ∈ Icc a b ×ˢ s, product x ∈ span P)
    (hc : ∀ k ∈ span P, (k.toNat.divisors.card:ℝ) ≤ C)
    (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hv : ∀ r ∈ s, ‖V r‖ ≤ B) (hw : ∀ n ∈ Icc a b, ‖W n‖ ≤ D)
    {E : ℝ}
    (h₁ : ‖∑ k ∈ Icc 1 J, signal Y Z J W V a b s k‖ ≤ E)
    (h₂ : ‖∑ k ∈ Icc 1 J, signal Y Z J (fun n => conj (W n)) (fun r => conj (V r)) a b s k‖ ≤ E) :
    ‖floors Y Z W V a b s‖ ≤ E + B*D*C*(cost J P Y + cost J P Z) := by
  rw [← signal_full] at h₁ h₂
  have hh := complex_total (C:=E) (s:=Icc a b ×ˢ s) (v:=fun x => W x.1 * V x.2)
    (Y:=fun x => Y/(x.1*x.2)) (Z:=fun x => Z/(x.1*x.2)) hj
  have hpos (x : ℤ × ℕ) (hx : x ∈ Icc a b ×ˢ s) :
      0 ≤ Y/((x.1:ℝ)*x.2) ∧ 0 ≤ Z/((x.1:ℝ)*x.2) := by
    have he := zero_lt_one.trans_le (hp.trans (mem_span.mp (hs x hx)).1)
    simp only [product,Int.cast_mul,Int.cast_natCast] at he
    exact ⟨div_nonneg hy.le he.le,div_nonneg hz.le he.le⟩
  refine (hh hpos h₁ (by simpa only [map_mul] using h₂)).trans (add_le_add_right ?_ E)
  calc
    _ ≤ ∑ x ∈ Icc a b ×ˢ s, B*D * (charge J (Y/(x.1*x.2)) + charge J (Z/(x.1*x.2))) := by
      refine sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right ?_
        (add_nonneg (charge_nonneg _ _) (charge_nonneg _ _)))
      rw [norm_mul,mul_comm]
      exact mul_le_mul (hv _ (mem_product.mp hx).2) (hw _ (mem_product.mp hx).1)
        (norm_nonneg _) hb
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (product_charge hp hy.ne' hs hc J) (product_charge hp hz.ne' hs hc J))
        (by positivity : 0 ≤ B*D)).trans_eq ?_
      ring

set_option maxHeartbeats 500000 in
theorem bilinear_floor (h : Side s R) (row : Row A a b) (hm : 0 < M)
    (hy : M^2/2 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ 2*M^2) (hlen : Z-Y ≤ M)
    (hs : Size A R U M) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hv : ∀ r ∈ s, ‖V r‖ ≤ B) (hw : ∀ n ∈ Icc a b, ‖W n‖ ≤ D)
    (hp : ∀ x ∈ Icc a b ×ˢ s, product x ∈ span (A*R))
    (hc : ∀ k ∈ span (A*R), (k.toNat.divisors.card:ℝ) ≤ C) (hj : 0 < J) :
    ‖floors Y Z W V a b s‖ ≤ B*D*(spectral J M U + C*(cost J (A*R) Y + cost J (A*R) Z)) := by
  have hp' : 1 ≤ A*R := one_le_mul_of_one_le_of_one_le row.pos h.pos
  have hy' : 0 < Y := lt_of_lt_of_le (by positivity) hy
  rw [mul_add,← mul_assoc (B*D) C]
  refine floor_estimate hp' hy' (hy'.trans_le hyz) hj hp hc hb hd hv hw ?_ ?_
  · rw [← signal_full]
    exact joint h row hm hy hyz hz hlen hs hb hd hv hw J
  · rw [← signal_full]
    refine joint (V:=fun r => conj (V r)) (W:=fun n => conj (W n)) h row hm hy hyz hz hlen hs hb hd ?_ ?_ J
    · exact fun r hr => by rw [Complex.norm_conj];exact hv r hr
    · exact fun n hn => by rw [Complex.norm_conj];exact hw n hn

end PrimeGaps.Fejer
