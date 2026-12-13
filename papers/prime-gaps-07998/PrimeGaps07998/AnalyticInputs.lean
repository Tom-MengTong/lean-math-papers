import PrimeGaps07998.MajorantProof
import PrimeGaps07998.FourierProof
import PrimeGaps07998.CrossProof

/-! Quantitative statements for a *fixed* even compactly supported smooth
test. Neither smooth approximation nor the choice of majorant is an input. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Filter
open scoped ContDiff

def Insertion : Prop :=
  ∀ w : ℝ → ℝ, RegularTest w →
  ∀ a : ℝ, 0 < a → ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x : ℝ in atTop,
      ‖weilRHS (window w a x) - shiftedRHS (outerN x) (outerColumn J x) 1 (window w a x)‖ ≤
        logM x * ε

def Residual : Prop :=
  ∀ w : ℝ → ℝ, RegularTest w →
  ∀ a : ℝ, 0 < a → ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε →
    ∀ m : ℝ → ℂ, ContDiff ℝ ∞ m → Majorant w m ε → ∀ᶠ x : ℝ in atTop,
      (archResidual (outerN x) (outerColumn J x) (logM x) (dilate m (bandwidth a x))).re ≤
        logM x * ε

def OuterBound : Prop :=
  ∀ w : ℝ → ℝ, RegularTest w →
  ∀ a t : ℝ, 0 < a → a < t → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x : ℝ in atTop, ¬hit x t →
      logM x * (a * (data w).denom - ε) ≤ ‖weilRHS (window w a x)‖

theorem smooth_reduction (hr : RealWeil) (hi : Insertion) (hc : Residual)
    (ho : OuterBound) : GapTheorem := by
  refine reduction hr cross (Fourier.approximation ?_) Fourier.certified_witness
  intro w hw
  exact ⟨hw.smooth.of_le (by simp),hw.compact,hi w hw,
    fun _ he => Fourier.majorant_exists hw.smooth hw.compact he,hc w hw,ho w hw⟩

end PrimeGaps
