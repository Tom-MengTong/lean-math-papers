import NAFamily

/-! Proposition 10.1 and the natural-order group-type theorem over
the original elliptic curve. The two Smith statements remain explicit
inputs at their own orderings. -/
open Filter FourSelmer.Twist FourSelmer.Walk FourSelmer.Sieve
open FourSelmer.Character FourSelmer.Natural
noncomputable section
namespace FourSelmer.Fixed

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (B : ℕ) (c : ℝ)

structure Citations : Prop where
  second : Character.Second B (Character.profile W) c
  first : Change.Qualitative (paths W)

variable {W B c}

theorem assemble (h : Good W) (L : Level B) (p : 0<c) (s : Citations W B c) :
    ∃ b, Compare.Data (members W) (paths W) B b c := by
  have t := s.first
  rw [←integer_profile] at t
  obtain ⟨b,v⟩ := Character.citations L s.second t
  rw [integer_profile] at v
  exact ⟨b,actual W h L p v⟩

theorem proposition (h : Good W) (L : Level B) (p : 0<c)
    (s : Citations W B c) (sf : Bool) :
    Near (sample (points sf) (paths W)) markov (Change.loss B+2) (c/2/2) := by
  obtain ⟨b,d⟩ := assemble h L p s
  exact Change.path_law L d.descending d.twist p d.smith sf

theorem conditional (h : Good W) (L : Level B) (p : 0<c)
    (s : Citations W B c) (sf : Bool) :
    ∀ᶠ H : ℕ in atTop, ∀ m, allowed (c/2/2) H m →
      Compare.Outcome (members W) sf H m (Change.loss B+2) (c/2/2) := by
  obtain ⟨b,d⟩ := assemble h L p s
  exact d.fibres sf

#print axioms assemble
#print axioms proposition
#print axioms conditional
end FourSelmer.Fixed
