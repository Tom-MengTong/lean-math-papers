module

public import CasselsArithmetic.CofiniteKummer
public import CasselsArithmetic.HasseLift
public import CasselsArithmetic.TateCriterion

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open QuotientAddGroup Filter
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)


/-- Support in the local error groups, before evaluating against
any right-hand Selmer class. -/
def AwayZero (ψ : Isogeny W.toAffine V.toAffine) (b : ∀ v, LocalError ψ v) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, b (.finite p.val p.property) = 0

theorem tuple_cofinite {z : rawMiddle ψ} {a} (ha : Represents ψ τ z a) :
    AwayZero ψ (tupleClass ψ a) := by
  unfold AwayZero
  filter_upwards [cofinite_point_zero W ψ.degree_ne_zero z] with p hp
  let v := Place.finite p.val p.property
  let φ := ψ.baseChange (Loc v)
  have k : W.pointRes (τ v) (pointClass ψ z) = 0 := hp (τ v)
  exact ((error_eq φ (a v) 0).mpr ((ha v).trans (k.trans (map_zero _).symm))).trans
    (map_zero _)

theorem diagonal_cofinite (b : rawKernel ψ) : AwayZero ψ (diagonal ψ τ b) := by
  have e : Represents ψ τ (rawIn ψ b) (fun v => ψ.kerRes (τ v) b) :=
    fun v => ((congrArg (W.pointRes (τ v))
      (ψ.explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff b)).trans
      (ψ.pointRes_kerCoeffIncl (τ v) b)).symm
  exact tuple_cofinite ψ τ e

theorem away_add {a b : ∀ v, LocalError ψ v} (ha : AwayZero ψ a) (hb : AwayZero ψ b) :
    AwayZero ψ (a + b) := by
  unfold AwayZero
  filter_upwards [ha,hb] with p hp hq
  change a (.finite p.val p.property) + b (.finite p.val p.property) = 0
  rw [hp,hq]
  exact zero_add (0 : LocalError ψ (.finite p.val p.property))

theorem saturated_errors {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (D : C →+ B) (P : B → Prop) (add : ∀ {a b}, P a → P b → P (a+b))
    (diag : ∀ c, P (D c)) {a b : B} (e : reduceErrors D b = reduceErrors D a)
    (ha : P a) : P b := by
  obtain ⟨c,hc⟩ := (reduce_zero D (b-a)).mp (by rw [map_sub,e,sub_self])
  exact (sub_eq_iff_eq_add.mp hc.symm).symm ▸ add (diag c) ha

set_option maxHeartbeats 380000 in
/-- Every representative of the error class vanishes off a finite
set, even when a different lift is chosen for each input. -/
theorem representative_cofinite (x : liftDomain ψ τ) (b : ∀ v, LocalError ψ v)
    (e : reduceErrors (diagonal ψ τ) b = tupleObstruction ψ τ x) : AwayZero ψ b := by
  obtain ⟨a,z,hz,ha⟩ := error_exists ψ τ x
  have s : tupleObstruction ψ τ x = tupleResidue ψ τ a := errorValue_eq ψ τ x hz ha
  exact @saturated_errors (∀ v, LocalError ψ v) (rawKernel ψ)
    inferInstance inferInstance (diagonal ψ τ) (AwayZero ψ) (fun {_ _} => away_add ψ)
    (diagonal_cofinite ψ τ) (tupleClass ψ a) b (e.trans s) (tuple_cofinite ψ τ ha)

theorem finite_tests {b : ∀ v, LocalError ψ v} (h : AwayZero ψ b) :
    Function.HasFiniteSupport (tateTerms ψ τ d b) := by
  apply (eventually_cofinite.mp h).subset
  intro p hp h0
  let : Fact p.val.Prime := ⟨p.property⟩
  exact hp ((congrArg (testAt ψ τ d p.val) h0).trans (map_zero _))

theorem tateLeft_eq_top : tateLeft ψ τ d = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,z,hz,ha⟩ := error_exists ψ τ x
  exact ⟨tupleClass ψ a,(errorValue_eq ψ τ x hz ha).symm,
    finite_tests ψ τ d (tuple_cofinite ψ τ ha)⟩

theorem forgetLeft_onto : Function.Surjective (forgetLeft ψ τ d) := by
  intro x
  exact ⟨⟨intoLift ψ τ (liftDomain_eq_top ψ τ d) x, by rw [tateLeft_eq_top];trivial⟩,rfl⟩

end
end CasselsRelations.Arith
