import PrimeGaps07998.ClosedThird
import PrimeGaps07998.LinePieces

/-! Uniform comparison for the actual signed third derivative. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Lines.Line
open Set Osc

structure Region (s : Line) (T B S C c : ℝ) (a b : ℤ) : Prop where
  large : 2 ≤ B
  size : 1 ≤ S
  scale : T = B*S^2
  bound : 1 ≤ C
  lower : 0 < c
  upper : c ≤ 1
  uniform : 1 ≤ C*c
  transverse : Transverse 2 c
  good : ∀ x ∈ Icc (a:ℝ) b, s.Good T 2 c x
  phase : ∀ x ∈ Icc (a:ℝ) b, s.phase x ∈ Icc (S^6/C) (C*S^6)
  coeff : ∀ x ∈ Icc (a:ℝ) b, |s.coeff T x| ≤ C
  width : (b:ℝ)-a ≤ C*T

structure Layer (S C c p l u : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1
  above : 1 ≤ p^4*S^2
  lower : c * (p/2)^4 ≤ l
  upper : l ≤ c
  cap : u ≤ c * p^4 ∨ p = 1 ∧ u = C

variable {s : Line} {T B S C c p l u : ℝ} {a b i k : ℤ}

theorem Region.pos (h : s.Region T B S C c a b) : 0 < T := by
  have h1 := h.large
  have h2 := h.size
  rw [h.scale]
  positivity

theorem Layer.level (d : Layer S C c p l u) (hc : 0 < c) : 0 < l := by
  have hp := d.pos
  exact lt_of_lt_of_le (by positivity) d.lower

theorem Layer.high (d : Layer S C c p l u) (hc : c ≤ 1) (hc' : 1 ≤ C) :
    u ≤ C * p^4 := by
  rcases d.cap with h|⟨hp,hu⟩
  · exact h.trans (mul_le_mul_of_nonneg_right (hc.trans hc') (by positivity))
  · simp [hp,hu]

theorem Region.slope_size (h : s.Region T B S C c a b) (d : Layer S C c p l u)
    {x : ℝ} (hx : x ∈ Icc (a:ℝ) b) (hx' : |s.coeff T x| ∈ Ioc l u) :
    s.phase x * |s.coeff T x| / T^3 ∈
    Icc (smallSlope B (16*C) p) (largeSlope B (16*C) p) := by
  have hc := h.bound
  have hb := h.large
  have hs := h.size
  have hp := d.pos
  have h0 := h.lower
  have ht := h.pos
  have hu := h.uniform
  obtain ⟨h1,h2⟩ := h.phase x hx
  have he := d.lower.trans hx'.1.le
  have he' := hx'.2.trans (d.high h.upper h.bound)
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul h1 he (by positivity) ((by positivity : 0 < S^6/C).le.trans h1))
      (pow_nonneg ht.le 3))
    rw [h.scale,smallSlope]
    field_simp
    linarith
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul h2 he' (abs_nonneg _) (by positivity)) (pow_nonneg ht.le 3)) ?_
    rw [h.scale,largeSlope]
    field_simp
    norm_num

theorem Region.slice_third (h : s.Region T B S C c a b) (d : Layer S C c p l u)
    (hik : i ≤ k) (hi : a ≤ i) (hk : k ≤ b)
    (hs : ∀ x ∈ Icc (i:ℝ) k, |s.coeff T x| ∈ Ioc l u)
    (hw : (k:ℝ)-i ≤ 16*C*p^4*T) :
    ‖segment (sample s.phase) i k‖ ≤ 33*(16*C)^3*p*budget B S := by
  have sub : Icc (i:ℝ) k ⊆ Icc (a:ℝ) b :=
    Icc_subset_Icc (Int.cast_le.mpr hi) (Int.cast_le.mpr hk)
  have hg : ∀ x ∈ Icc (i:ℝ) k, s.regularAt x :=
    fun x hx => (h.good x (sub hx)).1
  have ht := h.pos
  have h1 : Along s.phase (deriv s.phase) i k :=
    fun x hx => ((hg x hx).dphase ht).differentiableAt.hasDerivAt
  have h2 : Along (deriv s.phase) (deriv (deriv s.phase)) i k :=
    fun x hx => ((hg x hx).dtwo ht).differentiableAt.hasDerivAt
  rw [h.scale] at hw
  refine closed_third_signed hik h.large (by linarith [h.size] : 0 < S)
    (by linarith [h.bound] : 1 ≤ 16*C) d.pos d.small d.above hw h1 h2 ?_
  rcases one_sign ht hg (fun x hx => (d.level h.lower).trans (hs x hx).1) with hpos|hneg
  · left
    intro x hx
    refine ⟨_,(hg x hx).dthree ht,?_⟩
    simpa only [abs_of_nonneg (hpos x hx),mem_Icc] using h.slope_size d (sub hx) (hs x hx)
  · right
    intro x hx
    refine ⟨_,((hg x hx).dthree ht).neg,?_⟩
    simpa only [abs_of_nonpos (hneg x hx),mul_neg,neg_div,mem_Icc] using
      h.slope_size d (sub hx) (hs x hx)

end PrimeGaps.Lines.Line
