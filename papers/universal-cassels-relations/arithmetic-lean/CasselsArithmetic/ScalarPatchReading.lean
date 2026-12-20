module

public import CasselsArithmetic.ScalarPatchSlots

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

def read (p : ℕ) [Fact p.Prime] : Slot ψ (finitePlace p) →+ (A →+ F) :=
  let φ := ψ.baseChange ℚ_[p]
  let e := (local_degree ψ ℚ_[p]).trans d
  let u := placeUnit ψ d (finitePlace p)
  let a := localFactor (φ.localTateKerWeilPairing u).flip φ.dual.kummerMap.range φ.kummerMap.range
    (fun _ hx _ hy => φ.localTateKerWeilPairing_eq_zero_of_mem_range_kummerMap u hy hx)
  (AddMonoidHom.compHom (ZMod.ringEquivCongr e).toAddMonoidHom).comp
    (a.compl₂ (fromSelmer ψ τ (finitePlace p)))

def component (p : Nat.Primes) : Slot ψ (fp p) →+ (A →+ F) :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  read ψ τ d p.val

include d in
theorem detects (p : Nat.Primes) (y : A)
    (h : ∀ a, component ψ τ d p a y = 0) :
    ψ.kerRes (τ (fp p)) y.val = 0 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let φ := ψ.baseChange ℚ_[p.val]
  let e := (local_degree ψ ℚ_[p.val]).trans d
  let u := placeUnit ψ d (finitePlace p.val)
  let k := ψ.kerRes (τ (fp p)) y.val
  refine (map_eq_zero_iff (φ.localTateKerWeilPairing u)
    (φ.localTateKerWeilPairing_bijective u).injective).mp ?_
  apply AddMonoidHom.ext
  intro b
  have j : ZMod.ringEquivCongr e (φ.localTateKerWeilPairing u k b) = 0 :=
    h (forget ψ (fp p) b)
  exact (map_eq_zero_iff _ (ZMod.ringEquivCongr e).injective).mp j

def cups (a : ∀ v, Raw ψ v) (y : A) (v : Place) : Br (Loc v) :=
  (ψ.baseChange (Loc v)).kerWeilBrauerPairing (placeUnit ψ d v) (ψ.kerRes (τ v) y.val) (a v)

theorem at_finite (a : ∀ v, Raw ψ v) (y : A) (p : Nat.Primes) :
    MS.finiteInv (cups ψ τ d a y) p =
      ZMod.toRatAddCircle 2 (component ψ τ d p (forget ψ (fp p) (a (fp p))) y) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let u := placeUnit ψ d (finitePlace p.val)
  let t := (ψ.baseChange ℚ_[p.val]).localTateKerWeilPairing u
    (ψ.kerRes (τ (fp p)) y.val) (a (fp p))
  exact ((ψ.baseChange ℚ_[p.val]).toRatAddCircle_localTateKerWeilPairing u
    (ψ.kerRes (τ (fp p)) y.val) (a (fp p))).symm.trans
      (MS.convert ((local_degree ψ _).trans d) t)

end ScalarPatch
end
end CasselsRelations.Arith
