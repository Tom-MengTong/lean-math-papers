module

public import CasselsArithmetic.ScalarPatchReading
public import CasselsArithmetic.BinaryCountTable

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

variable (P : Finset Nat.Primes)


def table : (∀ p : ↥P, Slot ψ (fp p.val)) →+ (A →+ F) :=
  @BinaryCount.combine ↥P inferInstance (fun p : ↥P => Slot ψ (fp p.val))
      (fun _ => inferInstance) ↥A inferInstance (fun i : ↥P => component ψ τ d i.val)

def pack (a : (∀ v, Raw ψ v)) : (∀ p : ↥P, Slot ψ (fp p.val)) := fun p => forget ψ _ (a (fp p.val))

def confined (a : (∀ v, Raw ψ v)) : Prop :=
  forget ψ .real (a .real) = 0 ∧ ∀ p : Nat.Primes, p ∉ P → forget ψ (fp p) (a (fp p)) = 0

theorem separates (enough : ∀ y : A, (∀ p ∈ P, ψ.kerRes (τ (fp p)) y.val = 0) → y = 0)
    (y : A) (k : ∀ w, table ψ τ d P w y = 0) : y = 0 := by
  apply enough y
  intro p hp
  exact detects ψ τ d p y
    (@BinaryCount.combine_one ↥P inferInstance (fun p : ↥P => Slot ψ (fp p.val))
      (fun _ => inferInstance) ↥A inferInstance (fun i : ↥P => component ψ τ d i.val) y k ⟨p,hp⟩)

include d in
theorem table_two (x : (∀ p : ↥P, Slot ψ (fp p.val))) : (2:ℕ) • x = 0 := funext fun i =>
  killed ψ d _ (x i)

end ScalarPatch
end
end CasselsRelations.Arith
