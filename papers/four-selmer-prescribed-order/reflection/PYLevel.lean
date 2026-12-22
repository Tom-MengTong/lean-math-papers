import PYEvent
import NDOrder

/-! Only the fixed old level, before adjoining primes from root
differences, is needed on the analytic side. -/
noncomputable section
open Filter FourSelmer.Twist FourSelmer.Walk FourSelmer.Sieve
open FourSelmer.Natural FourSelmer.Gaussian FourSelmer.Character FourSelmer.Fixed
namespace FourSelmer.Smith
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

/-- Smith II in its character ordering, at one prescribed old level.
There is no assertion here about the heights on the integers. -/
def AtBase (h : Good W) : Prop :=
  ∃ c : ℝ, 0 < c ∧ FavoredLaw W h (Old.level W) c

lemma at_base (s : SecondEstimate W) (h : Good W) : AtBase W h := by
  obtain ⟨c,p,a⟩ := s h _ (Old.allowed W) (Old.outside W) (checked W h)
  refine ⟨c,p,?_⟩
  simpa only [FavoredLaw,OnCell,l1,branch_eq,weight_eq] using a

lemma path_stable : TwistInvariant (paths W) := by
  intro u j d t
  have cong {Y Z : WeierstrassCurve ℚ} [Y.IsElliptic] [Z.IsElliptic] (a : Y=Z) :
      Tower.path Y=Tower.path Z := by subst Z;rfl
  apply cong
  rw [family,family,Twist.same j t]

theorem cites_at_base {A : ℕ} (l : Level A) (r : Reflection.Reverses A (paths W))
    (h : Good W) (s : AtBase W h) :
    ∃ c : ℝ, 0 < c ∧ Citations W (Old.level W) c := by
  obtain ⟨c,p,g⟩ := s
  have e := (remove_filter W h _ _).mp g
  refine ⟨c,p,e,?_⟩
  have L := Old.allowed W
  choose b hb using cell_error L e
  rw [integer_profile] at hb
  have desc : ∀ k, k ≠ 0 → Antitone (paths W k) := fun d _ => Tower.decreasing (family W d)
  have t := Reflection.identify l r (path_stable W) L desc p hb
  exact Reflection.origin_of_balance L desc (path_stable W) p hb t

theorem integer_at_base {A : ℕ} (l : Level A) (r : Reflection.Reverses A (paths W))
    (h : Good W) (s : AtBase W h) : ∃ c, Statement W c := by
  obtain ⟨c,p,v⟩ := cites_at_base W l r h s
  obtain ⟨b,D⟩ := assemble h (Old.allowed W) p v
  have pp := half_pos (half_pos D.pos)
  refine ⟨c/2/2,pp,delta_window pp,?_,?_⟩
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

#print axioms at_base
#print axioms cites_at_base
#print axioms integer_at_base
end FourSelmer.Smith
