module

public import CasselsArithmetic.EveryPlaceImage

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace EveryPlace
open Primes CasselsRelations.Frame
variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

variable {I : Type} [Fintype I] {o : Old I}
  (a : Admissible o D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

open Delta
variable (τ : Places)
local notation "X" => Xcurve r D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "Z" => Z1 (AbsoluteGaloisGroup ℚ) U
variable {x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2}

include a c b v w

theorem on_row (x : S) (i : Place) {z} (e : Rep τ x i z) :
    point (localize (τ i) (rows h k hg)) z := by
  rw [point_iff,rows_two,show H1pi _ _ z = _ from e]
  exact (compatible h k hg a c b v w τ i _).mpr (local_mem τ x i)

/-- Transport the very same global lifting cochain and correction.
Only local four-Kummer representatives have to be chosen again. -/
theorem move {d : Data τ x y} {u : MS.LocalBr} (p : Summands h h hg τ d u) :
    ∃ t, Summands h k hg τ d t := by
  have loc (i : Place) : ∃ z γ, corrected (localRaised (τ i) d.f) (localRep (τ i) d.w)
      (localCorrection (τ i) d.κ) (localize (τ i) (rows h k hg)) z γ := by
    obtain ⟨z,iz⟩ := exists_lift _
      (on_row h k hg a c b v w τ x i (rep_at τ d i).1)
    obtain ⟨_,γ,e,_⟩ := p.2 i
    exact ⟨z,extend _ _ _ _ _ e iz⟩
  choose z γ e using loc
  exact ⟨fun i => unitsRepH2Equiv _ (H2pi _ _ (γ i)),
    (common _ _ _ _ _).mp p.1,fun i => ⟨z i,γ i,e i,rfl⟩⟩

theorem relative {d : Data τ x y} {u : MS.LocalBr} (p : Summands h h hg τ d u)
    (m : Function.HasFiniteSupport (MS.finiteInv u)) :
    ∃ t, Summands h k hg τ d t ∧ Function.HasFiniteSupport (MS.finiteInv t) ∧
      Relative h h k hg τ x y (total u - total t) := by
  obtain ⟨t,e⟩ := move h k hg a c b v w τ p
  have j := together h h k hg τ p e
  have nz := finite_profile h h k hg τ (joint_profile h h k hg τ j)
  have eq : MS.finiteInv t = MS.finiteInv u - MS.finiteInv (fun i => u i - t i) := by
    funext f
    let _ : Fact f.val.Prime := ⟨f.property⟩
    change invMap ℚ_[f.val] (t (finitePlace f.val)) = invMap ℚ_[f.val] (u (finitePlace f.val)) -
      invMap ℚ_[f.val] (u (finitePlace f.val) - t (finitePlace f.val))
    erw [map_sub,sub_sub_cancel]
  have ft : Function.HasFiniteSupport (MS.finiteInv t) := eq.symm ▸ m.sub nz
  exact ⟨t,e,ft,joint_sum h h k hg τ j m ft⟩

end EveryPlace
end
end CasselsRelations.Arith
