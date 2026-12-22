import NBCycles
import NAResults

/-! Every admissible ramification set, in particular the prime
support used to compute the actual height. -/
open FourSelmer.Character TauCeti FourSelmer.Twist
noncomputable section
namespace FourSelmer.Favored
variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (h : Good W) {T : AddSubgroup (N W)}

theorem uncofavored_on_curve (i : T ≤ two (N W))
    (e : ∀ σ, Nat.card (Hzero (onQuotient (acts W h) i) (closed σ : Set _)) =
      Nat.card (Hzero (rho W) (closed σ : Set _))) :
    T = ⊥ ∨ T = two (N W) :=
  classify W h i (fun σ => closed σ) mem_closed e

def decomposition (p : ℕ) : Set (AbsoluteGaloisGroup ℚ) :=
  if g : p.Prime then
    have : Fact p.Prime := ⟨g⟩
    Set.range (absoluteGaloisGroupMap (L:=ℚ_[p]) (K:=ℚ) IsSepClosed.lift)
  else ∅

theorem all_favored (i : T ≤ two (N W)) (B : ℕ) (χ : X ℚ) :
    ratio (acts W h) i (Character.support B χ) decomposition ≤ 1 :=
  tamagawa W h i _ _

#print axioms uncofavored_on_curve
#print axioms all_favored
end FourSelmer.Favored
