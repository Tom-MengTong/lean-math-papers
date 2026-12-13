import PrimeGaps07998.BandEstimate
import PrimeGaps07998.Rectangle

/-! Sum the exact truncated Fourier polynomial. The two endpoints share the last, possibly incomplete, band. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Strips Fejer Ratios Finset

structure Plain (L d s : ℝ) (a b : ℕ) : Prop where
  lo : p L (1+d-s) ≤ a
  hi : (b:ℝ)+1 ≤ 2*p L (1+d-s)

variable {L d s Y Z c C D : ℝ} {r u : ℤ} {a b J : ℕ} {W : ℤ → ℂ}

theorem signal_charge (h : Ends L Y Z) (h₀ : Basic L c) (hc : Law c C)
    (hg : Grouping.Range d s) (g : Plain L d s a b) (hr : Row (p L s) r u)
    (hd : 0 ≤ D) (hw : ∀ q ∈ Icc r u, ‖W q‖ ≤ D)
    (hj : 0 < J) (hJ : (J:ℝ) ≤ p L (d+α)) :
    ‖∑ j ∈ Icc 1 J, signal Y Z J W (fun _ => 1) r u (Icc a b) j‖ ≤
      5*L*(2*D*bandCost C L) := by
  have hl := h₀.big
  have hl' := zero_lt_one.trans_le hl
  have hp := bc_pos hc.pos hl'
  have hu : (J:ℝ) ≤ exp (2*L) := hJ.trans (pmono hl'.le (by unfold α;linarith [hg.dhi]))
  refine le_trans (dyadic (C:=2*D*bandCost C L) (by positivity) ?_)
    (mul_le_mul_of_nonneg_right (log_bounds hl hj hu).2.1 (by positivity))
  intro K t hk _ ht ht'
  let k := log K/L
  have hk0 : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hk1 : 0 < (K:ℝ) := zero_lt_one.trans_le hk0
  have hk' : p L k = K := pobtain hl' hk1
  have hk2 : k ≤ d+α := by
    have hh := log_le_log hk1 ((show (K:ℝ) ≤ t by exact_mod_cast ‹K ≤ t›).trans
      ((Nat.cast_le.mpr ht').trans hJ))
    rw [plog] at hh
    exact (div_le_iff₀ hl').mpr hh
  have hs : Slice L d s k := ⟨hl,hg,div_nonneg (log_nonneg hk0) hl'.le,hk2⟩
  have hb : Frame (Icc K t) a b (p L k) (p L (1+d-s)) := by
    refine ⟨g.lo,by linarith [g.hi],fun j hj' => ?_⟩
    rw [hk']
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj'
    exact ⟨Nat.cast_le.mpr hj₁,by exact_mod_cast hj₂.trans ht⟩
  let f (j : ℕ) := (K:ℂ)*(Fejer.coeff J j:ℂ)*(1:ℂ)
  have hf (j) (hj' : j ∈ Icc K t) : ‖f j‖ ≤ 1 :=
    coeff_le hk ht' (B:=(1:ℝ)) (s:={0}) (V:=fun _ => 1) (by simp) (j,0) (mem_product.mpr ⟨hj',by simp⟩)
  have hh := band hs h₀ hc h.low h.order h.high h.length hb hr hd hw hf
  rw [hk'] at hh
  rw [signal_band _ _ _ _ _ _ _ _ _ hk]
  exact hh

theorem Plain.span (g : Plain L d s a b) (hr : Row (p L s) r u)
    (x : ℤ × ℕ) (hx : x ∈ Icc r u ×ˢ Icc a b) :
    product x ∈ Fejer.span (p L (1+d)) := by
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp (mem_product.mp hx).1
  obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_product.mp hx).2
  have hy₁ := hr.lo.trans (Int.cast_le.mpr hx₁)
  have hy₂ := (Int.cast_le.mpr hx₂).trans hr.hi
  have he : p L s * p L (1+d-s) = p L (1+d) := by rw [pmul];congr 1;ring
  rw [mem_span,product,Int.cast_mul,Int.cast_natCast,← he]
  refine ⟨mul_le_mul hy₁ (g.lo.trans (Nat.cast_le.mpr ha)) (pos _ _).le
    ((pos _ _).le.trans hy₁),?_⟩
  have ht := mul_le_mul hy₂ (show (x.2:ℝ)+1 ≤ 2*p L (1+d-s) by linarith [(Nat.cast_le (α:=ℝ)).mpr hb,g.hi])
    (by positivity) (show 0 ≤ 2*p L s by have := pos L s;positivity)
  linarith [hr.pos]

end PrimeGaps.Free
