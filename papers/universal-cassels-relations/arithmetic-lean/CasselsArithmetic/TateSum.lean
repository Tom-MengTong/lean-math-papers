module

public import CasselsArithmetic.RestrictedSum
public import CasselsArithmetic.RealObstruction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

/-- All finite places, including 2. The real error is zero for the paper's isogenies
by `real_error_zero`. No claim about infinity is needed for this definition. -/
def tateTerms (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) :
    (∀ v, LocalError ψ v) →+ (Nat.Primes → (ψ.dual.selmerGroup (L := Loc) τ →+ ZMod 2)) :=
  AddMonoidHom.mk' (fun a p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    testAt ψ τ d p.val (a (finitePlace p.val))) (by
    intro a b
    funext p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact map_add (testAt ψ τ d p.val) (a (finitePlace p.val)) (b (finitePlace p.val)))

/-- Raw lifts whose obstruction has a representative of finite test support. -/
def tateLeft (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) :=
  summableLeft (A := ↥(liftDomain ψ τ)) (B := ∀ v, LocalError ψ v) (C := rawKernel ψ)
    (S := ↥(ψ.dual.selmerGroup (L := Loc) τ)) (I := Nat.Primes)
    (diagonal ψ τ) (tupleObstruction ψ τ) (tateTerms ψ τ d)

/-- Classes satisfying reciprocity against the summable diagonal. -/
def tateRight (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) :=
  reciprocalRight (B := ∀ v, LocalError ψ v) (C := rawKernel ψ)
    (S := ↥(ψ.dual.selmerGroup (L := Loc) τ)) (I := Nat.Primes)
    (diagonal ψ τ) (tateTerms ψ τ d)

-- Pass the four group instances explicitly below. Inferring them during
-- specialization unfolds the cohomology models and exceeds the heartbeat limit.
/-- A well-defined finite-place Tate sum on two explicit subgroups. -/
def tateSum (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) :
    tateLeft ψ τ d →+ tateRight ψ τ d →+ ZMod 2 :=
  @restrictedPair ↥(liftDomain ψ τ) (∀ v, LocalError ψ v) (rawKernel ψ)
    ↥(ψ.dual.selmerGroup (L := Loc) τ) Nat.Primes
    inferInstance inferInstance inferInstance inferInstance
    (diagonal ψ τ) (tupleObstruction ψ τ) (tateTerms ψ τ d)

theorem tateSum_eq (x : tateLeft ψ τ d) (y : tateRight ψ τ d) {a : ∀ v, LocalError ψ v}
    (e : reduceErrors (A := rawKernel ψ) (B := ∀ v, LocalError ψ v) (diagonal ψ τ) a =
      tupleObstruction ψ τ x.val)
    (s : Function.HasFiniteSupport (tateTerms ψ τ d a)) :
    tateSum ψ τ d x y = (∑ᶠ p, tateTerms ψ τ d a p) y.val :=
  @restrictedValue_eq ↥(liftDomain ψ τ) (∀ v, LocalError ψ v) (rawKernel ψ)
    ↥(ψ.dual.selmerGroup (L := Loc) τ) Nat.Primes
    inferInstance inferInstance inferInstance inferInstance
    (diagonal ψ τ) (tupleObstruction ψ τ) (tateTerms ψ τ d) x a e s y

theorem projected_zero (x : tateLeft ψ τ d)
    (l : x.val.val ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range) :
    tateSum ψ τ d x = 0 :=
  @restrictedPair_zero ↥(liftDomain ψ τ) (∀ v, LocalError ψ v) (rawKernel ψ)
    ↥(ψ.dual.selmerGroup (L := Loc) τ) Nat.Primes
    inferInstance inferInstance inferInstance inferInstance
    (diagonal ψ τ) (tupleObstruction ψ τ) (tateTerms ψ τ d) x
    ((tuple_zero_iff ψ τ d _).mpr ((obstruction_exact ψ τ d _).mpr l))

/-- Actual Selmer projections belong to the left domain and annihilate the right domain. -/
theorem lifted_zero (x : ψ.dual.selmerGroup (L := Loc) τ)
    (hx : x ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range) :
    ∃ z : tateLeft ψ τ d, z.val.val = x ∧ tateSum ψ τ d z = 0 := by
  obtain ⟨y,hy⟩ := hx
  have h : x ∈ liftDomain ψ τ :=
    ⟨y.val,(ψ.coe_selmerGroupTorsionToDual (L := Loc) τ y).symm.trans (congrArg Subtype.val hy)⟩
  let u : liftDomain ψ τ := ⟨x,h⟩
  have k := (tuple_zero_iff ψ τ d u).mpr ((obstruction_exact ψ τ d _).mpr ⟨y,hy⟩)
  have hu : u ∈ tateLeft ψ τ d :=
    @summable_of_zero ↥(liftDomain ψ τ) (∀ v, LocalError ψ v) (rawKernel ψ)
      ↥(ψ.dual.selmerGroup (L := Loc) τ) Nat.Primes
      inferInstance inferInstance inferInstance inferInstance
      (diagonal ψ τ) (tupleObstruction ψ τ) (tateTerms ψ τ d) u k
  exact ⟨⟨u,hu⟩,rfl,projected_zero ψ τ d _ ⟨y,hy⟩⟩

end
end CasselsRelations.Arith
