import PYBalance
import NDExternal

/-! The only distribution result used in this reduction is Smith II
at represented tuples. The old level may be enlarged once. -/
noncomputable section
open Filter Topology FourSelmer.Natural FourSelmer.Walk FourSelmer.Sieve
open FourSelmer.Twist FourSelmer.Character FourSelmer.Fixed
namespace FourSelmer.Smith
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

theorem origin_from_reversal (s : SecondEstimate W) (h : Good W)
    {B : ℕ} (L : Level B) (old : Old.Outside W B) (r : Reflection.Reverses B (paths W)) :
    Change.Qualitative (paths W) := by
  obtain ⟨c,p,g⟩ := s h _ L old (checked W h)
  have e : Character.Second B (Character.profile W) c := by
    apply (remove_filter W h _ _).mp
    simpa only [FavoredLaw,OnCell,l1,branch_eq,weight_eq] using g
  choose b hb using cell_error L e
  rw [integer_profile] at hb
  apply Reflection.qualitative (b:=b) L (fun d _ => Tower.decreasing (family W d)) _ p hb r
  intro u j d t
  have cong {Y Z : WeierstrassCurve ℚ} [Y.IsElliptic] [Z.IsElliptic] (a : Y=Z) :
      Tower.path Y=Tower.path Z := by subst Z;rfl
  apply cong
  rw [family,family,Twist.same j t]

#print axioms origin_from_reversal
end FourSelmer.Smith
