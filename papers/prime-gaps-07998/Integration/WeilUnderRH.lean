import PrimeGaps07998.Weil
import Zeta23.Statement.SeamClosed
import Zeta23.WeilEF.Main

/-! The public explicit formula, specialized to the real-height convention
of the paper. Only the RH input remains in this file. -/

noncomputable section
namespace PrimeGaps

theorem realWeil_of_RH (hr : RiemannHypothesis) : RealWeil := by
  have line : ∀ ρ : StripZero, ρ.val.re = 1 / 2 :=
    fun ρ => Zeta23.RH_implies_on_line hr ρ.property
  refine ⟨line, fun ρ => Zeta23.zetaSeam.one_le_mult _ ρ.property, ?_⟩
  intro k hk hc
  let raw := fun ρ : StripZero =>
    (mult ρ : ℂ) * transform k (Zeta23.gammaOf ρ.val)
  have e : zeroTerm k = raw := by
    funext ρ
    dsimp only [raw, zeroTerm, Zeta23.gammaOf]
    rw [height_real (line ρ)]
  rw [e]
  exact Zeta23.WeilEF.EF_lit_zeta Zeta23.zetaSeam k hk hc

end PrimeGaps
