import PrimeGaps07998.FrequencyBlock

/-! Sum all positive frequencies without losing the endpoint difference. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Ratios Real

variable {A R U M Y Z B D : ℝ} {s : Finset ℕ} {a b : ℤ}
  {W : ℤ → ℂ} {V : ℕ → ℂ}

structure Side (s : Finset ℕ) (R : ℝ) : Prop where
  pos : 1 ≤ R
  size : ∀ r ∈ s, R ≤ r ∧ (r:ℝ) ≤ 2*R

theorem Side.box (h : Side s R) {K t : ℕ} (hk : 0 < K) (ht : t ≤ 2*K) :
    Box (Icc K t ×ˢ s) K R := by
  refine ⟨by exact_mod_cast hk,h.pos,?_,fun x hx => h.size x.2 (mem_product.mp hx).2⟩
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp hx).1
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu.trans ht⟩

def spectral (J : ℕ) (M U : ℝ) :=
  ((Nat.log 2 J:ℝ)+1)*(32000 * (M/U^2)*√(1+log (2*J)))

theorem joint (h : Side s R) (row : Row A a b) (hm : 0 < M)
    (hy : M^2/2 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ 2*M^2) (hlen : Z-Y ≤ M)
    (hs : Size A R U M) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hv : ∀ r ∈ s, ‖V r‖ ≤ B) (hw : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) (J : ℕ) :
    ‖∑ x ∈ Icc a b ×ˢ s, W x.1 * V x.2 *
      delta J (Y/(x.1*x.2)) (Z/(x.1*x.2))‖ ≤ B*D*spectral J M U := by
  rw [signal_full]
  let C := 32000 * B * D * (M/U^2) * √(1+log (2*J))
  have hc : 0 ≤ C := by unfold C;positivity
  refine (dyadic hc ?_).trans_eq (by unfold C spectral;ring)
  intro K t hk _ ht htj
  rw [signal_band Y Z J W V a b s t hk]
  refine (bilinear (h.box hk ht) row hm hy hyz hz hlen hs hb hd
    (coeff_le hk htj hv) hw).trans ?_
  have hkj : (K:ℝ) ≤ J := by exact_mod_cast (show K ≤ J by omega)
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_right
    (log_le_log (by positivity) (mul_le_mul_of_nonneg_left hkj (by norm_num))) _)) (by positivity)

end PrimeGaps.Fejer
