module

public import CasselsArithmetic.WeilRestriction
public import CasselsArithmetic.HasseLift
public import CasselsArithmetic.TateSum

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

/-- Global cup product with a dual Selmer class. -/
def globalCup (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    (a : rawKernel ψ) (y : ψ.dual.selmerGroup (L := Loc) τ) : Br ℚ :=
  ψ.kerWeilBrauerPairing (by rw [d]; exact two_unit ℚ) a y.val

variable (a : rawKernel ψ) (y : ψ.dual.selmerGroup (L := Loc) τ)

theorem globalCup_two : (2:ℕ) • globalCup ψ τ d a y = 0 := by
  have e := ψ.degree_nsmul_kerWeilBrauerPairing (by rw [d]; exact two_unit ℚ) a y.val
  exact (congrArg (fun n : ℕ => n • globalCup ψ τ d a y) d).symm.trans e

set_option maxHeartbeats 700000 in
theorem globalCup_res (v : Place)
    (u : IsUnit ((ψ.baseChange (Loc v)).degree : Loc v)) :
    brBaseChange ℚ (Loc v) (globalCup ψ τ d a y) =
      (ψ.baseChange (Loc v)).kerWeilBrauerPairing u (ψ.kerRes (τ v) a)
        (localArgument ψ τ v y).val := by
  obtain ⟨z,e⟩ := global_lift ψ τ d y
  rw [globalCup, localArgument_val, ← e]
  exact restrict_ker_weil ψ (τ v) _ u a z

theorem cup_at_real (s : Function.Surjective (ψ.baseChange ℝ).kummerMap) :
    brBaseChange ℚ ℝ (globalCup ψ τ d a y) = 0 := by
  have u : IsUnit ((ψ.baseChange (Loc .real)).degree : Loc .real) := by
    rw [local_degree, d]; exact two_unit _
  exact (globalCup_res ψ τ d a y .real u).trans
    (((ψ.baseChange (Loc .real)).kerWeilBrauerPairing_eq_zero_iff u _ _).mpr
      ((ψ.baseChange (Loc .real)).kerH1WeilPairing_eq_zero_of_mem_range_kummerMap u
        (s _) (localArgument ψ τ .real y).property))

set_option maxHeartbeats 550000 in
theorem cup_at_prime (p : ℕ) [Fact p.Prime] :
    brBaseChange ℚ (Loc (finitePlace p)) (globalCup ψ τ d a y) = 0 ↔
      testAt ψ τ d p (diagonal ψ τ a (finitePlace p)) y = 0 := by
  let k := (local_degree ψ ℚ_[p]).trans d
  have u : IsUnit ((ψ.baseChange ℚ_[p]).degree : ℚ_[p]) := by rw [k]; exact two_unit _
  have e := globalCup_res ψ τ d a y (finitePlace p) u
  rw [e]
  let z := ψ.kerRes (τ (finitePlace p)) a
  let t := localArgument ψ τ (finitePlace p) y
  change (ψ.baseChange ℚ_[p]).kerWeilBrauerPairing u z t.val = 0 ↔
    ZMod.ringEquivCongr k ((ψ.baseChange ℚ_[p]).localTateKerWeilPairing u z t.val) = 0
  erw [(ψ.baseChange ℚ_[p]).kerWeilBrauerPairing_eq_zero_iff u z t.val,
    (ψ.baseChange ℚ_[p]).localTateKerWeilPairing_apply u z t.val,
    map_eq_zero_iff _ (ZMod.ringEquivCongr k).injective, AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff]

end
end CasselsRelations.Arith
