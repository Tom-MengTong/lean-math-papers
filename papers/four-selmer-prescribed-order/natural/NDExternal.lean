import NDLevel
import NDModel

/-! The two external distribution estimates, at their original
cutoffs. Smith II is used only at globally represented local tuples.
All probabilities are defined from the curve and from uniform
alternating matrices. No integer-order quantitative estimate is an input. -/
open Filter Topology FourSelmer.Walk FourSelmer.Natural
open FourSelmer.Twist FourSelmer.Sieve FourSelmer.Fixed FourSelmer.Character
noncomputable section
namespace FourSelmer.Smith

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

/-- Smith I, Theorem 1.5, case (3), evaluated on the all-zero path. -/
def First : Prop :=
  Good W → Tendsto (Change.firstCount (paths W)) atTop (𝓝 (weight averaged nullPath))

/-- Smith II, Theorem 2.14, alternating case, parity invariant.
The elliptic specialization includes Smith I, Examples 4.4 and 4.13. -/
def SecondEstimate : Prop :=
  ∀ (h : Good W) (B : ℕ), Level B → Old.Outside W B → Checks W h →
    ∃ c : ℝ, 0 < c ∧ ∀ t : Tuple B, (∃ χ, tuple B χ = t) →
      ∃ b : Bool, ∀ᶠ Y : ℕ in atTop,
        (∑' w : {w : Path // Antitone w},
           |empirical (selected W h B t Y) (Character.profile W) w.val -
            weight (initial b.toNat) w.val|) ≤ speed c Y

structure Inputs : Prop where
  first : First W
  second : SecondEstimate W

theorem specialize (h : Good W) (s : Inputs W) :
    ∃ c : ℝ, 0 < c ∧ Citations W (Old.level W) c := by
  obtain ⟨c,p,g⟩ := s.second h _ (Old.allowed W) (Old.outside W) (checked W h)
  have q := s.first h
  rw [zero_weight] at q
  refine ⟨c,p,(remove_filter W h _ _).mp ?_,q⟩
  simpa only [FavoredLaw,OnCell,l1,branch_eq,weight_eq] using g

theorem from_curve (h : Good W) (s : Inputs W) :
    ∃ (b : Change.Parity) (c : ℝ),
      Compare.Data (members W) (paths W) (Old.level W) b c := by
  obtain ⟨c,p,e⟩ := specialize W h s
  obtain ⟨b,t⟩ := assemble h (Old.allowed W) p e
  exact ⟨b,c,t⟩

#print axioms specialize
#print axioms from_curve
end FourSelmer.Smith
