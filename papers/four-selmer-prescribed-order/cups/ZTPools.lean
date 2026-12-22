import ZTSigns
import ZTGood
import ZTCover

/-! The pair of signed products gives enough mutually distinct global
classes, simultaneously ordinary outside the chosen finite table. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Patch
open Plane MiddlePatch
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (D : Flat X)
    (ρ : Places) {P : Finset Nat.Primes}

def signedPair (D : Flat X) (t : Seeds P) : Coh X 2 :=
  D.merge (value (seed t.1)) (value (seed t.2))

theorem pair_injective (P : Finset Nat.Primes) :
    Function.Injective (signedPair (P:=P) D) := by
  intro t u e
  have a := congrArg (D.extract D.a) e
  have b := congrArg (D.extract D.b) e
  rw [signedPair,signedPair,(D.coordinates _ _).1,(D.coordinates _ _).1] at a
  rw [signedPair,signedPair,(D.coordinates _ _).2,(D.coordinates _ _).2] at b
  exact Prod.ext (distinguish a) (distinguish b)

theorem pair_confined (h : ∀ p, p ∉ P → Regular X p) (t : Seeds P) :
    confined X P (spread X ρ (signedPair D t)) := by
  intro p hp
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let j : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p.val] := ρ (fp p)
  exact good_unit D j (h p hp) _ (seed t.1) (seed t.2)
    (D.coordinates _ _).1 (D.coordinates _ _).2 (seed_unit _ _ hp) (seed_unit _ _ hp)

#print axioms pair_injective
#print axioms pair_confined
end FourSelmer.Patch
