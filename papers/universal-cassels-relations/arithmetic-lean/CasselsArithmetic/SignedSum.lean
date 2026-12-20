module

public import CasselsArithmetic.SignedReal
import Mathlib.Algebra.FiniteSupport.Basic

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed
open Function

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ


def row (x : S) : S →+ ZMod 2 :=
  let a := (normalize ψ τ d x).choose_spec.2.choose
  ∑ᶠ p, tateTerms ψ τ d (tupleClass ψ a) p

variable {x y : ψ.dual.selmerGroup (L := Loc) τ} {z w : rawMiddle ψ} {a b : Errors ψ}

theorem chosen (x : S) :
    ∃ z, rawOut ψ z = x.val ∧ ∃ a : Errors ψ, Represents ψ τ z a ∧ a .real = 0 ∧
      ∀ y, row ψ τ d x y = ∑ᶠ p, tateTerms ψ τ d (tupleClass ψ a) p y := by
  let h := normalize ψ τ d x
  refine ⟨h.choose,h.choose_spec.1,h.choose_spec.2.choose,
    h.choose_spec.2.choose_spec.1,h.choose_spec.2.choose_spec.2,fun y => ?_⟩
  exact eval_finsum y _ (finite_tests ψ τ d
    (tuple_cofinite ψ τ h.choose_spec.2.choose_spec.1))

theorem zero_real (h : a .real = 0) (y : S) : MS.cups ψ τ d a y .real = 0 := by
  rw [MS.cups,h,map_zero]
  rfl

set_option maxHeartbeats 900000 in
/-- A single normalized right lift determines the value for every
left lift with split real cup, even when its real error is nonzero. -/
theorem evaluate (ez : rawOut ψ z = x.val) (ha : Represents ψ τ z a)
    (s : MS.cups ψ τ d a y .real = 0) :
    (∑ᶠ p, tateTerms ψ τ d (tupleClass ψ a) p y) = row ψ τ d y x := by
  obtain ⟨w,ew,b,hb,r,f⟩ := chosen ψ τ d y
  rw [f]
  apply binary_eq
  have m := read_support ψ τ d (tuple_cofinite ψ τ ha) y
  have n := read_support ψ τ d (tuple_cofinite ψ τ hb) x
  rw [← finsum_add_distrib m n]
  have hr := (liftCup_place ψ τ d ez ew ha hb .real (placeUnit ψ d .real)).trans
    ((congrArg₂ (· + ·) s (zero_real ψ τ d r x)).trans (zero_add _))
  apply binary_reciprocity (liftCup ψ d z w) (liftCup_two ψ d z w) hr _
    (HasFiniteSupport.add m n)
  intro p
  let : Fact p.val.Prime := ⟨p.property⟩
  exact liftCup_prime ψ τ d ez ew ha hb p.val

theorem symmetry (x y : S) : row ψ τ d x y = row ψ τ d y x := by
  obtain ⟨z,e,a,h,r,f⟩ := chosen ψ τ d x
  exact (f y).trans (evaluate ψ τ d e h (zero_real ψ τ d r y))

def form : S →+ S →+ ZMod 2 :=
  AddMonoidHom.mk' (row ψ τ d) (by
    intro x y
    apply AddMonoidHom.ext
    intro t
    rw [AddMonoidHom.add_apply,symmetry ψ τ d (x+y),map_add,symmetry ψ τ d x,
      symmetry ψ τ d y])

end Signed
end
end CasselsRelations.Arith
