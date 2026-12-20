module

public import CasselsArithmetic.ThetaLocal

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

omit [W.IsElliptic] [V.IsElliptic] in
include d in
theorem placeUnit (v : Place) : IsUnit ((ψ.baseChange (Loc v)).degree : Loc v) := by
  rw [local_degree,d];exact two_unit _

/-- Compatibility is required only on global lifts. No reciprocity over
test rows and no self-test vanishing are assumed. -/
structure ThetaData (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    (t : ψ.dual.selmerGroup (L := Loc) τ) where
  q : rawMiddle ψ → Br ℚ
  two : ∀ z, (2:ℕ) • q z = 0
  atPlace : ∀ v, ThetaLocal (ψ.baseChange (Loc v)) (placeUnit ψ d v) (localArgument ψ τ v t).val
  res : ∀ z v, brBaseChange ℚ (Loc v) (q z) = (atPlace v).q (middleRes ψ (τ v) z)

variable {t x : ψ.dual.selmerGroup (L := Loc) τ} (Q : ThetaData ψ τ d t)
    {z : rawMiddle ψ} (ez : rawOut ψ z = x.val) {a} (ha : Represents ψ τ z a)

include ez ha in
set_option maxHeartbeats 800000 in
theorem theta_place (v : Place) :
    brBaseChange ℚ (Loc v) (Q.q z) =
      (ψ.baseChange (Loc v)).kerWeilBrauerPairing (placeUnit ψ d v) (a v)
        (localArgument ψ τ v (t+x)).val := by
  rw [Q.res,ThetaLocal.expand _ (Q.atPlace v) _ (a v) (middle_kummer ψ τ ha v _),
    map_add (localArgument ψ τ v) t x, AddSubgroup.coe_add,
    map_add ((ψ.baseChange (Loc v)).kerWeilBrauerPairing (placeUnit ψ d v) (a v))]
  congr 2
  rw [localArgument_val ψ τ v x, ← ez,middle_out]

include ez ha in
set_option maxHeartbeats 800000 in
theorem theta_prime (p : ℕ) [Fact p.Prime] :
    brBaseChange ℚ (Loc (finitePlace p)) (Q.q z) = 0 ↔
      testAt ψ τ d p (tupleClass ψ a (finitePlace p)) (t+x) = 0 := by
  rw [theta_place ψ τ d Q ez ha]
  let k := (local_degree ψ ℚ_[p]).trans d
  let u := placeUnit ψ d (finitePlace p)
  let b := a (finitePlace p)
  let l := localArgument ψ τ (finitePlace p) (t+x)
  change (ψ.baseChange ℚ_[p]).kerWeilBrauerPairing u b l.val = 0 ↔
    ZMod.ringEquivCongr k ((ψ.baseChange ℚ_[p]).localTateKerWeilPairing u b l.val) = 0
  erw [(ψ.baseChange ℚ_[p]).kerWeilBrauerPairing_eq_zero_iff u b l.val,
    (ψ.baseChange ℚ_[p]).localTateKerWeilPairing_apply u b l.val,
    map_eq_zero_iff _ (ZMod.ringEquivCongr k).injective, AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff]

variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
    (h : tateRight ψ τ d = ⊤)

include Q s in
/- The diagonal is the functional represented by t, even before
showing that t is projected. -/
set_option maxHeartbeats 950000 in
theorem theta_characteristic (y : ψ.dual.selmerGroup (L := Loc) τ) :
    fullTate ψ τ d h y t = fullTate ψ τ d h y y := by
  obtain ⟨w,e⟩ := global_lift ψ τ d y
  obtain ⟨b,r⟩ := local_tuple ψ τ y w e
  apply binary_eq
  rw [← map_add,fullTate_lift ψ τ d h y (t+y) e r]
  apply binary_reciprocity (Q.q w) (Q.two w)
    ((theta_place ψ τ d Q e r .real).trans (real_test_zero ψ τ s _ _ _)) _
    (read_support ψ τ d (tuple_cofinite ψ τ r) (t+y))
  intro p
  let : Fact p.val.Prime := ⟨p.property⟩
  exact theta_prime ψ τ d Q e r p.val

include Q s in
theorem theta_alternating (ht : t ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range)
    (y : ψ.dual.selmerGroup (L := Loc) τ) : fullTate ψ τ d h y y = 0 :=
  (theta_characteristic ψ τ d Q s h y).symm.trans (fullTate_projected_right ψ τ d s h y t ht)

include s in
theorem theta_rational (P : W.toAffine.Point)
    (T : ThetaData ψ τ d (connecting ψ.dual (L := Loc) τ P))
    (y : ψ.dual.selmerGroup (L := Loc) τ) : fullTate ψ τ d h y y = 0 :=
  theta_alternating ψ τ d T s h ⟨middle ψ (L := Loc) τ d P,middle_image ψ (L := Loc) τ d P⟩ y

end
end CasselsRelations.Arith
