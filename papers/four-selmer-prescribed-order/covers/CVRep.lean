import CVAdic
import DescentInput
import GeometricRow

/-! Read a triple from the actual cohomological Selmer class using the
two-descent equivalence, with all finite places and the real place. -/
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open FourSelmer.Place.Cover
namespace FourSelmer.Pick
variable {W : WeierstrassCurve ℚ} {τ : QFinPlaces} {σ : QRealPlace}
  {d P M U V a b c : ℚ}

abbrev Two (W : WeierstrassCurve ℚ) (τ : QFinPlaces) (σ : QRealPlace) :=
  ↥(Tier.sel W τ (fun _ : Unit => σ) 2)

def explicit₂ (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    (τ : QFinPlaces) (σ : QRealPlace) :=
  W.selmerGroupTwoMulEquivSelmerGroup₂ (by norm_num) ℤ (fun _ : Unit => ℝ) τ (fun _ => σ)

def Represents [W.IsElliptic] [W.IsCharNeTwoNF] (x : Two W τ σ)
    (U V a b c : ℚ) : Prop :=
  Family.Writes W.toAffine U V a b c (explicit₂ W τ σ (Multiplicative.ofAdd x))

theorem Represents.local_point (p : ℕ) [Fact p.Prime]
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    [W.IsElliptic] [W.IsCharNeTwoNF] (hw : W = Family.curve d P M)
    {x : Two W τ σ} (h : Represents x (2*d*P) (2*d*M) a b c) :
    Nonempty (Sol (↑(2*d*P):ℚ_[p]) ↑(2*d*M) a b c) := by
  subst W
  exact Family.adic_sol p hd hp hm hs
    (explicit₂ _ τ σ (Multiplicative.ofAdd x)) h

#print axioms explicit₂
#print axioms Represents.local_point
end FourSelmer.Pick
