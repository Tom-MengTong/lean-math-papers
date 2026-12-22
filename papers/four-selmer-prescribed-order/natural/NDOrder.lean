import NDExternal

/-! Joint consequences with the original two hypotheses on W.
All cutoffs are shared by the two conventions of integer sampling. -/
open Filter FourSelmer.Walk FourSelmer.Natural FourSelmer.Gaussian
open FourSelmer.Twist FourSelmer.Sieve FourSelmer.Sample
noncomputable section
namespace FourSelmer.Smith

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]
def cost := Change.loss (Old.level W) + 2

structure Statement (c : ℝ) : Prop where
  pos : 0 < c
  window : 0 < delta c ∧ delta c ^ 2 * Real.log 2 < c/4
  all : ∀ᶠ H : ℕ in atTop, ∀ sf : Bool,
    (∀ U : Set Path, |sample (points sf) (paths W) H U - markov U| ≤ cost W * speed c H) ∧
    ∀ m, allowed c H m → Compare.Outcome (members W) sf H m (cost W) c
  separated : ∀ {A ε : ℝ}, 0 ≤ A → 0 < ε →
    ∃ L : ℕ, ∀ H h : ℕ, L ≤ H → L ≤ h → ∀ sf : Bool, ∀ m,
      allowed c H m → centralOrder A h m →
      ∀ {I : Type} [Fintype I] {a : I → ℝ} {x : I → Row} {z : ℝ},
      (∀ i, 0 ≤ a i) → Result A h m a x z →
      0 ≤ 1 - variation (Compare.whole (members W) sf H m) (Compare.sparseType m a x) ∧
      1 - variation (Compare.whole (members W) sf H m) (Compare.sparseType m a x) < ε

theorem integer (h : Good W) (s : Inputs W) : ∃ c, Statement W c := by
  obtain ⟨b,c,D⟩ := from_curve W h s
  have p := half_pos (half_pos D.pos)
  refine ⟨c/2/2,p,delta_window p,?_,?_⟩
  · apply eventually_all.mpr
    intro sf
    exact (Change.path_law D.old D.descending D.twist D.pos D.smith sf).and (D.fibres sf)
  intro A ε a e
  obtain ⟨L,r⟩ := D.separation true a e
  obtain ⟨K,t⟩ := D.separation false a e
  refine ⟨max L K,fun H n p q sf => ?_⟩
  cases sf
  · exact t H n (le_trans (le_max_right _ _) p) (le_trans (le_max_right _ _) q)
  · exact r H n (le_trans (le_max_left _ _) p) (le_trans (le_max_left _ _) q)

#print axioms integer
end FourSelmer.Smith
