import FNGroup
import CVTorsion
import FNHeight

/-! Pass from finite 2-Selmer to finite generation and the precise
rank-zero interpretation of j on every input of the sample. -/
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {p d : ℕ} {l k : ℤ} {a P M : ℚ} [(Family.curve a P M).IsElliptic]

theorem finite_generation (τ : QFinPlaces) (σ : QRealPlace)
    (ha : a ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0) :
    AddGroup.FG (Family.curve a P M).toAffine.Point := by
  have := finite_two τ σ ha hp hm hs
  exact Family.descent _ (K₂ _ τ σ) (kum_zero _ τ σ)

theorem RowSize.mordell (s : RowSize l k p d) (ν : Bool)
    (τ : QFinPlaces) (σ : QRealPlace) :
    AddGroup.FG (model ν l k p d).toAffine.Point := by
  have := s.nonsingular ν
  obtain ⟨hd,hp,hm⟩ := s.shifts ν
  exact finite_generation τ σ hd hp hm (s.sum ν)

theorem RowSize.actual (s : RowSize l k p d) (ν : Bool)
    (τ : QFinPlaces) (σ : QRealPlace) :
    (realRow (rational τ σ) ν l k p d).valid :=
  s.valid_of_fg ν τ σ (s.mordell ν τ σ)

#print axioms finite_generation
#print axioms RowSize.actual
end FourSelmer.Pick
