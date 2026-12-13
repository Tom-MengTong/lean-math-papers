import PrimeGaps07998.Routed
import PrimeGaps07998.ShortFrame

/-! Uniform floor discrepancy for a full fine box with the sharp test on its selected product. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Sets ι} {G : Finset ι} {f : Weights ι} {w : ι → ℝ}
  {L t c C d y z : ℝ} {x : Tuple ι}

theorem frame_total (h : Ample L c C) (u : Profile L t A G f) (l : Lengths L A w)
    (be : Regime L y z (exp (t*L))) :
    |total A G f (cutoff L β) (top L t y) y z| ≤ boxPrice L := by
  by_cases live : ∃ x ∈ full A, prodAt G x ≤ top L t y
  · obtain ⟨a,ha,hcut⟩ := live
    let d := (∑ i, w i) - 1
    have hw : ∑ i, w i = 1+d := by unfold d; ring
    rcases lt_or_ge d (-0.01) with hs | hs
    · exact l.tiny h u be hw hs _ _
    obtain ⟨r,h₁,h₂,hr⟩ := l.route h u be ha hcut hw hs
    exact l.routed h u be ha hw h₁ h₂ hr
  · unfold total
    rw [sum_eq_zero,abs_zero]
    · exact (box_pos L).le
    · intro a ha
      have hoff : prodAt G a ∉ Ioc (cutoff L β) (top L t y) := fun h' =>
        live ⟨a,ha,(mem_Ioc.mp h').2⟩
      simp [gate,hoff]

end PrimeGaps.HB
