module

public import CasselsArithmetic.XTheta

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology
open TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace MS
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "R" => Isogeny.Hom.KerCoeff (ofIsogeny ψ.dual)
local notation "π₁" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ.dual)
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)


/-- The sum of local invariants in ℚ/ℤ. At infinity we require the
Brauer class itself to vanish. -/
abbrev LocalBr := ∀ v : Place, Br (Loc v)

def finiteInv (C : LocalBr) (p : Nat.Primes) : AddCircle (1:ℚ) :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  invMap ℚ_[p.val] (C (finitePlace p.val))

structure Total (C : LocalBr) (t : AddCircle (1:ℚ)) : Prop where
  real : C .real = 0
  support : Function.HasFiniteSupport (finiteInv C)
  sum : ∑ᶠ p, finiteInv C p = t

variable (a : ∀ v, rawKernel (ψ.baseChange (Loc v))) (y : ψ.dual.selmerGroup (L := Loc) τ)

def cups (v : Place) : Br (Loc v) :=
  (ψ.baseChange (Loc v)).kerWeilBrauerPairing (placeUnit ψ d v) (a v)
    (localArgument ψ τ v y).val

theorem convert {m : ℕ} (e : m = 2) (x : ZMod m) :
    ZMod.toRatAddCircle m x = ZMod.toRatAddCircle 2 (ZMod.ringEquivCongr e x) := by
  subst m
  rfl

theorem finite_cup (p : Nat.Primes) :
    finiteInv (cups ψ τ d a y) p =
      ZMod.toRatAddCircle 2 (tateTerms ψ τ d (tupleClass ψ a) p y) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let u := placeUnit ψ d (finitePlace p.val)
  let t := (ψ.baseChange ℚ_[p.val]).localTateKerWeilPairing u
    (a (finitePlace p.val)) (localArgument ψ τ (finitePlace p.val) y).val
  exact ((ψ.baseChange ℚ_[p.val]).toRatAddCircle_localTateKerWeilPairing u
    (a (finitePlace p.val)) (localArgument ψ τ (finitePlace p.val) y).val).symm.trans
      (convert ((local_degree ψ _).trans d) t)

variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
  {x : ψ.dual.selmerGroup (L := Loc) τ} {z : rawMiddle ψ}

theorem cup_total (e : rawOut ψ z = x.val) (r : Represents ψ τ z a) :
    Total (cups ψ τ d a y)
      (ZMod.toRatAddCircle 2 (fullTate ψ τ d (right_of_real ψ τ d s) x y)) := by
  have k := read_support ψ τ d (tuple_cofinite ψ τ r) y
  refine ⟨real_test_zero ψ τ s _ _ y, k.subset ?_,?_⟩
  · intro p hp v
    apply hp
    rw [finite_cup,show tateTerms ψ τ d (tupleClass ψ a) p y = 0 from v,map_zero]
  · rw [fullTate_lift ψ τ d _ x y e r,map_finsum _ k]
    exact congrArg (fun b : Nat.Primes → AddCircle (1:ℚ) => ∑ᶠ p, b p)
      (funext (finite_cup ψ τ d a y))

end MS

end
end CasselsRelations.Arith
