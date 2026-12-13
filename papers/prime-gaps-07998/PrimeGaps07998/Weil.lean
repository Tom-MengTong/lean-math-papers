import PrimeGaps07998.Quadratic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# A real-ordinate Weil interface

These definitions refer only to Mathlib. The separate external build supplies
the proof from the pinned RH and explicit-formula developments. Both signs
of the ordinates are retained. The index is a zero, not an ordinate with its
multiplicity discarded.
-/
noncomputable section
namespace PrimeGaps
open Complex MeasureTheory
open scoped Real ArithmeticFunction ComplexConjugate

abbrev StripZero := {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

def mult (ρ : StripZero) : ℕ := (analyticOrderAt riemannZeta ρ.val).toNat

def transform (k : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, k u * Complex.exp (I * z * (u : ℂ))

def gammaWeight (r : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log π

def weilRHS (k : ℝ → ℂ) : ℂ :=
  transform k (I / 2) + transform k (-I / 2) -
    ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) *
      (k (Real.log n) + k (-Real.log n)) +
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, transform k r * (gammaWeight r : ℂ)

def zeroTerm (k : ℝ → ℂ) (ρ : StripZero) : ℂ :=
  (mult ρ : ℂ) * transform k ρ.val.im

structure RealWeil : Prop where
  line : ∀ ρ : StripZero, ρ.val.re = 1 / 2
  multiplicity : ∀ ρ : StripZero, 1 ≤ mult ρ
  formula : ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (zeroTerm k) ∧ ∑' ρ : StripZero, zeroTerm k ρ = weilRHS k

theorem height_real {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    (ρ - 1 / 2) / I = (ρ.im : ℂ) := by
  rw [div_eq_iff I_ne_zero]
  apply Complex.ext <;> simp [hr]

/-- The Dirichlet polynomial P in SPECTRUM, parametrized by real ordinates. -/
def polynomial (N : ℕ) (a : Column) (t : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 N, ((a d / Real.sqrt d : ℝ) : ℂ) *
    Complex.exp (-I * (t : ℂ) * (Real.log d : ℂ))

theorem polynomial_neg (N : ℕ) (a : Column) (t : ℝ) :
    polynomial N a (-t) = conj (polynomial N a t) := by
  unfold polynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  simp only [Complex.conj_ofReal, Complex.ofReal_neg, map_mul, map_neg, Complex.conj_I,
    neg_neg, neg_mul, mul_neg]

/-- The same-direction square is used *before* the norm. -/
theorem same_direction (N : ℕ) (a : Column) (t : ℝ) :
    polynomial N a t * polynomial N a (-t) = ((‖polynomial N a t ^ 2‖ : ℝ) : ℂ) := by
  rw [polynomial_neg, Complex.mul_conj, norm_pow, Complex.normSq_eq_norm_sq]

/-- Summable majorant version of the triangle step, keeping the zero
multiplicity in the term. No square root of the right side is taken. -/
theorem square_majorization (N : ℕ) (a : Column) (k : ℝ → ℂ)
    (major : StripZero → ℝ) (h : ∀ ρ, ‖zeroTerm k ρ‖ ≤ major ρ)
    (hs : Summable fun ρ => major ρ * ‖polynomial N a ρ.val.im‖ ^ 2) :
    Summable (fun ρ => zeroTerm k ρ * polynomial N a ρ.val.im ^ 2) ∧
    ‖∑' ρ : StripZero, zeroTerm k ρ * polynomial N a ρ.val.im ^ 2‖ ≤
      ∑' ρ : StripZero, major ρ * ‖polynomial N a ρ.val.im‖ ^ 2 := by
  have hb : ∀ ρ : StripZero, ‖zeroTerm k ρ * polynomial N a ρ.val.im ^ 2‖ ≤
      major ρ * ‖polynomial N a ρ.val.im‖ ^ 2 := by
    intro ρ
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (h ρ) (sq_nonneg _)
  have ht := Summable.of_norm_bounded hs hb
  exact ⟨ht, (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum hb hs)⟩

end PrimeGaps
