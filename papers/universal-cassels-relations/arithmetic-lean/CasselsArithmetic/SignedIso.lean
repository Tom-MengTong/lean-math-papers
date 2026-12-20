module

public import CasselsArithmetic.SignedSum

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ


theorem total {x y : S} {z : rawMiddle ψ} {a : Errors ψ}
    (e : rawOut ψ z = x.val) (r : Represents ψ τ z a) (s : MS.cups ψ τ d a y .real = 0) :
    MS.Total (MS.cups ψ τ d a y) (ZMod.toRatAddCircle 2 (form ψ τ d x y)) := by
  have k := read_support ψ τ d (tuple_cofinite ψ τ r) y
  refine ⟨s,k.subset ?_,?_⟩
  · intro p hp v
    apply hp
    rw [MS.finite_cup,show tateTerms ψ τ d (tupleClass ψ a) p y = 0 from v,map_zero]
  · change _ = ZMod.toRatAddCircle 2 (row ψ τ d x y)
    rw [symmetry,← evaluate ψ τ d e r s,map_finsum _ k]
    exact congrArg (fun b : Nat.Primes → AddCircle (1:ℚ) => ∑ᶠ p, b p)
      (funext (MS.finite_cup ψ τ d a y))

open MS
set_option maxHeartbeats 1300000 in
theorem iso (x y : S) (t : AddCircle (1:ℚ)) :
    IsoValue ψ τ d x.val y.val t ↔ ZMod.toRatAddCircle 2 (form ψ τ d x y) = t := by
  have E (a : Errors ψ) :
      (fun v => (ψ.baseChange (Loc v)).kerWeilBrauerPairing (placeUnit ψ d v)
        (a v) (rightRes ψ (τ v) y.val)) = cups ψ τ d a y := by
    funext v
    rw [cups,localArgument_val]
  constructor
  · rintro ⟨z,e,a,h,w⟩
    rw [E] at w
    exact (total ψ τ d (x:=x) e ((represents_iff ψ τ d z a).mpr h) w.real).sum.symm.trans w.sum
  rintro rfl
  obtain ⟨z,e,a,r,h⟩ := normalize ψ τ d x
  refine ⟨z,e,a,(represents_iff ψ τ d z a).mp r,?_⟩
  rw [E]
  exact total ψ τ d e r (zero_real ψ τ d h y)

theorem agrees (s : Function.Surjective (ψ.baseChange ℝ).kummerMap) (x y : S) :
    form ψ τ d x y = fullTate ψ τ d (right_of_real ψ τ d s) x y := by
  apply ZMod.toRatAddCircle_injective 2
  exact (iso ψ τ d x y _).mp ((iso_iff ψ τ d x y s _).mpr rfl)

end Signed
end
end CasselsRelations.Arith
