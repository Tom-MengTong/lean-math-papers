module

public import CasselsArithmetic.ScalarPatchTotal
public import CasselsArithmetic.ScalarPatchNaturality
public import CasselsArithmetic.ExactSumLaw

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "B" => ψ.dual.selmerGroup (L := Loc) τ
local notation "A" => ψ.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Delta Filter
def diag (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) :
    rawKernel ψ.dual →+ ∀ v, Raw ψ v :=
  AddMonoidHom.mk' (fun c v => rightRes ψ (τ v) c)
    (fun a b => funext fun v => map_add (rightRes ψ (τ v)) a b)

def Finitely (a : ∀ v, Raw ψ v) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, forget ψ (fp p) (a (fp p)) = 0

def KilledBy (a : ∀ v, Raw ψ v) : Prop :=
  ∀ y : A, total (cups ψ τ d a y) = 0

theorem diagonal_finite (z : rawKernel ψ.dual) : Finitely ψ (diag ψ τ z) := by
  filter_upwards [diagonal_cofinite ψ.dual τ z] with p hp
  exact (diag_zero ψ τ _ _).mpr hp

theorem reciprocity (z : rawKernel ψ.dual) : KilledBy ψ τ d (diag ψ τ z) := by
  intro y
  let u : IsUnit (ψ.degree : ℚ) := by rw [d];exact two_unit ℚ
  let w := ψ.kerWeilBrauerPairing u y.val z
  have j : cups ψ τ d (diag ψ τ z) y = ExactSum.base w :=
    funext fun v => (natural ψ d (τ v) u (placeUnit ψ d v) y.val z).symm
  rw [j]
  exact ExactSum.all w ((congrArg (fun m : ℕ => m • w) d).symm.trans
    (ψ.degree_nsmul_kerWeilBrauerPairing u y.val z))

end ScalarPatch
end
end CasselsRelations.Arith
