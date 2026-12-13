import PrimeGaps07998.ShortLine

/-!
# A length bound uniform over all short directions

The estimate uses only the absolute value of the derivative at the
mean-value point. A separate root count is needed before summing intervals.
-/
noncomputable section
namespace PrimeGaps.Lines
open Set

def Transverse (R c : ℝ) := ∀ a b v : ℝ, (a,b,v) ∈ box R →
    |a-b| ≤ c → |P a b v| ≤ c → c ≤ |DP a b v|

namespace Line

def Good (s : Line) (T R c x : ℝ) : Prop :=
  s.regularAt x ∧
  (s.m.rate T x,s.m'.rate T x,s.d.rate T x) ∈ box R ∧
  |s.m.rate T x - s.m'.rate T x| ≤ c

variable {s : Line} {T R c x y ℓ : ℝ}

theorem regularAt.continuousAt (hs : s.regularAt x) (ht : 0 < T) :
    ContinuousAt (s.coeff T) x := (hs.flow ht).polynomial.continuousAt

theorem Good.slope (h : s.Good T R c x) (ht : 0 < T)
    (hc : Transverse R c) (hp : |s.coeff T x| ≤ c) :
    c ≤ |deriv (s.coeff T) x| * T := by
  have he : deriv (s.coeff T) x =
      DP (s.m.rate T x) (s.m'.rate T x) (s.d.rate T x) / T := (h.1.flow ht).polynomial.deriv
  rw [he, abs_div,abs_of_pos ht,div_mul_cancel₀ _ ht.ne']
  exact hc _ _ _ h.2.1 h.2.2 hp

theorem short_length (ht : 0 < T) (hc₀ : 0 < c) (hc : Transverse R c) (hl : ℓ ≤ c)
    (hxy : x ≤ y) (hg : ∀ t ∈ Icc x y, s.Good T R c t)
    (hs : ∀ t ∈ Icc x y, |s.coeff T t| ≤ ℓ) :
    y - x ≤ 2*ℓ*T/c := by
  have hx := hs x (left_mem_Icc.mpr hxy)
  have hy := hs y (right_mem_Icc.mpr hxy)
  have h₀ : 0 ≤ ℓ := (abs_nonneg _).trans hx
  rcases hxy.eq_or_lt with h|h
  · rw [h,sub_self]
    positivity
  have hcont : ContinuousOn (s.coeff T) (Icc x y) :=
    fun t hmem => ((hg t hmem).1.continuousAt ht).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (s.coeff T) (Ioo x y) :=
    fun t hmem => ((hg t (Ioo_subset_Icc_self hmem)).1.flow ht).polynomial.differentiableAt
      |>.differentiableWithinAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (s.coeff T) h hcont hdiff
  have hz' := Ioo_subset_Icc_self hz
  have hb := (hg z hz').slope ht hc ((hs z hz').trans hl)
  rw [he,abs_div, abs_of_pos (sub_pos.mpr h),div_mul_eq_mul_div,
    le_div_iff₀ (sub_pos.mpr h)] at hb
  have hd : |s.coeff T y - s.coeff T x| ≤ 2 * ℓ := by
    linarith [abs_sub (s.coeff T y) (s.coeff T x)]
  exact (le_div_iff₀ hc₀).mpr (by
    rw [mul_comm (y-x)]
    exact hb.trans (mul_le_mul_of_nonneg_right hd ht.le))

end Line
end PrimeGaps.Lines
