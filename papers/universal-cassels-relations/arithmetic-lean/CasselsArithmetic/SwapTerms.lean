module

public import CasselsArithmetic.LiftCup
import Mathlib.Algebra.FiniteSupport.Basic

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)


open Function
theorem read_support {c : ∀ v, LocalError ψ v} (k : AwayZero ψ c)
    (x : ψ.dual.selmerGroup (L := Loc) τ) :
    Function.HasFiniteSupport (fun p => tateTerms ψ τ d c p x) := by
  apply (finite_tests ψ τ d k).subset
  intro p hp h
  exact hp (DFunLike.congr_fun h x)

variable {x y : ψ.dual.selmerGroup (L := Loc) τ}
  {z w : rawMiddle ψ} (ez : rawOut ψ z = x.val) (ew : rawOut ψ w = y.val)
  {a b} (ha : Represents ψ τ z a) (hb : Represents ψ τ w b)

include ez ew ha hb in
set_option maxHeartbeats 600000 in
theorem liftCup_prime (p : ℕ) [Fact p.Prime] :
    brBaseChange ℚ (Loc (finitePlace p)) (liftCup ψ d z w) = 0 ↔
      testAt ψ τ d p (tupleClass ψ a (finitePlace p)) y +
      testAt ψ τ d p (tupleClass ψ b (finitePlace p)) x = 0 := by
  let k := (local_degree ψ ℚ_[p]).trans d
  have u : IsUnit ((ψ.baseChange ℚ_[p]).degree : ℚ_[p]) := by rw [k];exact two_unit _
  let A := a (finitePlace p)
  let B := b (finitePlace p)
  let X := (localArgument ψ τ (finitePlace p) x).val
  let Y := (localArgument ψ τ (finitePlace p) y).val
  rw [liftCup_place ψ τ d ez ew ha hb (finitePlace p) u]
  refine (brauer_sum_zero (ψ.baseChange ℚ_[p]) u A B X Y).trans ?_
  let e := ZMod.ringEquivCongr k
  let v := (ψ.baseChange ℚ_[p]).localTateKerWeilPairing u A Y
  let t := (ψ.baseChange ℚ_[p]).localTateKerWeilPairing u B X
  change v + t = 0 ↔ e v + e t = 0
  rw [← map_add, map_eq_zero_iff _ e.injective]

include ez ew ha hb in
/-- Global reciprocity for the two orders of the same sum. -/
theorem swap_terms (s : Function.Surjective (ψ.baseChange ℝ).kummerMap) :
    (∑ᶠ p, tateTerms ψ τ d (tupleClass ψ a) p y) +
    (∑ᶠ p, tateTerms ψ τ d (tupleClass ψ b) p x) = 0 := by
  have m := read_support ψ τ d (tuple_cofinite ψ τ ha) y
  have n := read_support ψ τ d (tuple_cofinite ψ τ hb) x
  rw [← finsum_add_distrib m n]
  apply binary_reciprocity (liftCup ψ d z w) (liftCup_two ψ d z w)
    (liftCup_real ψ τ d ez ew ha hb s) _ (HasFiniteSupport.add m n)
  intro p
  let : Fact p.val.Prime := ⟨p.property⟩
  exact liftCup_prime ψ τ d ez ew ha hb p.val

end
end CasselsRelations.Arith
