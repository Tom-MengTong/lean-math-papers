import ZTChange
import CasselsArithmetic.ScalarPatchDetect

/-! Finite primes alone detect global classes for the split torsion plane.
The prime 2 is needed to distinguish the final sign. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Patch
open Plane
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (D : Flat X) (ρ : Places)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

theorem detect_axis {v : X.TorsionCoeff 2} (n : v ≠ 0) (x : Coh X 2)
    (hx : ∀ p : Nat.Primes, X.torsionRes (ρ (fp p)) 2 x = 0) :
    D.extract v x = 0 := by
  obtain ⟨u,z,zu,sf,a⟩ := class_normal (D.extract v x)
  have e : z = 1 := by
    apply ScalarPatch.local_squares _ sf
    intro p hp
    let j : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p] := ρ (fp ⟨p,hp.out⟩)
    have t := class_commutes j D n x u a
    have b : X.torsionRes j 2 x = 0 := hx ⟨p,hp.out⟩
    rw [b,map_zero] at t
    have w := (value_zero_iff _).mp t.symm
    change IsSquare (algebraMap ℚ ℚ_[p] u.val) at w
    rwa [zu,map_intCast] at w
  have r : u = 1 := Units.ext (by rw [zu,e,Int.cast_one,Units.val_one])
  rw [a,r]
  simp [value]

include D in
theorem detect (x : Coh X 2) (hx : ∀ p : Nat.Primes, X.torsionRes (ρ (fp p)) 2 x = 0) :
    x = 0 :=
  D.separates _ _ ((detect_axis D ρ D.pa x hx).trans (map_zero _).symm)
    ((detect_axis D ρ D.pb x hx).trans (map_zero _).symm)

local notation "A" => X.selmerGroup (L:=Loc) ρ 2
include D in
theorem enough_places [Finite A] :
    ∃ S : Finset Nat.Primes, ∀ y : A, (∀ p ∈ S, X.torsionRes (ρ (fp p)) 2 y.val = 0) →
      y = 0 := by
  have e (y : A) : ∃ p : Nat.Primes, X.torsionRes (ρ (fp p)) 2 y.val = 0 → y = 0 := by
    by_contra! a
    exact (a ⟨2,by decide⟩).2 (Subtype.ext (detect D ρ _ (fun p => (a p).1)))
  choose p hp using e
  let _ := Fintype.ofFinite A
  exact ⟨Finset.univ.image p,fun y q => hp y (q _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))⟩

#print axioms detect
#print axioms enough_places
end FourSelmer.Patch
