import CVTorsion
import CVPoint
import RationalRoots

/-! Comparison with the cohomological Kummer map at rational points,
including the three roots. This step uses Tau Ceti's Kummer compatibility. -/
open WeierstrassCurve.Affine FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {d P M : ℚ} [(Family.curve d P M).IsElliptic]
  (τ : QFinPlaces) (σ : QRealPlace)

lemma kummer_explicit (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    (v : W.toAffine.Point) :
    (explicit₂ W τ σ (Multiplicative.ofAdd (K₂ W τ σ v)) : W.toAffine.M) =
      W.toAffine.μ₀ v := by
  exact TauCeti.TwoDescent.cohomologicalMap_kummerMap W (by norm_num) v

lemma kummer_visible (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    {x y : ℚ} (e : (Family.curve d P M).toAffine.Nonsingular x y) :
    Represents (K₂ _ τ σ (Point.some x y e)) (2*d*P) (2*d*M)
      (Family.entry x (x+2*d*P) (x-2*d*M))
      (Family.entry (x+2*d*P) x (x-2*d*M)) (Family.entry (x-2*d*M) x (x+2*d*P)) := by
  unfold Represents
  rw [kummer_explicit,μ₀_some]
  obtain ⟨u,hu,hu'⟩ := Family.rep_class (Family.curve d P M).toAffine x
  exact ⟨_,u,hu,hu',by simpa only [neg_mul] using Family.three_entries d P M x hd hp hm hs⟩

#print axioms kummer_explicit
#print axioms kummer_visible
end FourSelmer.Pick
