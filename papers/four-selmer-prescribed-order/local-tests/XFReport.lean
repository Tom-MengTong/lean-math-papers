import XFIndex

/-! No pairing comparison on discarded rows. On the retained rows,
the remaining hypothesis concerns individual lifts of marked classes. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick

def FibreTests (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (P Q : Finset ℕ) (n h : ℕ) : Prop :=
  ∀ m p, Input P Q n h l k m p →
    ∀ [_he : (model ν l k p (twist m)).IsElliptic], LiftTest τ σ ν l k p (twist m)

theorem FibreTests.reports {τ : QFinPlaces} {σ : QRealPlace} {ν : Bool} {l k : ℤ}
    {P Q : Finset ℕ} {n h : ℕ} (T : FibreTests τ σ ν l k P Q n h)
    (S : ∀ m ∈ tuples n Q, ∀ p ∈ P, RowSize l k p (twist m))
    (H : FullSample τ σ ν l k P Q n h)
    (R : Reports τ σ ν l k P Q n h (fullIndex τ σ ν l k)) :
    let x := realRow (rational τ σ) ν l k
    Reports τ σ ν l k P Q n h (fun p d => ((x p d).r,(x p d).j)) ∧
    ∀ m p, Input P Q n h l k m p →
      (x p (twist m)).j % 2 = (x p (twist m)).r % 2 := by
  intro x
  constructor
  · intro m p i
    have s := S _ i.1 _ i.2.1
    have := s.nonsingular ν
    exact (Covered.actual_index s (H _ _ i).1 (T _ _ i)).trans (R _ _ i)
  intro m p i
  have s := S _ i.1 _ i.2.1
  have := s.nonsingular ν
  obtain ⟨C,B⟩ := H m p i
  obtain ⟨D,_⟩ := Covered.first s C B (T _ _ i)
  exact (s.structured ν τ σ).2 ⟨D.B,D.rad⟩

#print axioms FibreTests.reports
end FourSelmer.Pick
