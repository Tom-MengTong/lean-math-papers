module

public import CasselsArithmetic.PrimeElimination

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)

variable {a b : ℚ} [(model a b).IsElliptic] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  (ψ : Isogeny W.toAffine (model a b).toAffine)
  (d : ψ.degree = 2) (t : OnlyTwo (W := model a b) (torsionT a b))
  {η : (ofIsogeny ψ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
  (j : Function.Bijective η) (τ : Places)

def IntRow (ψ : Isogeny W.toAffine (model a b).toAffine)
    (η : (ofIsogeny ψ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
    (z : ℤ) (c : rawKernel ψ) : Prop :=
  ∃ u : ℚˣ, (u:ℚ) = z ∧ explicitCoeff1 _ _ η continuous_of_discreteTopology c = value u

include j in
theorem intRow_exists {z : ℤ} (nz : z ≠ 0) : ∃ c, IntRow ψ η z c := by
  let u := Units.mk0 (z:ℚ) (by exact_mod_cast nz)
  obtain ⟨c,hc⟩ := (explicitCoeff1_bijective _ _ j).surjective (value u)
  exact ⟨c,u,rfl,hc⟩

include d t j in
theorem intRow_zero {z : ℤ} {c : rawKernel ψ} (e : IntRow ψ η z c) (p : ℕ) [Fact p.Prime] :
    diagonal ψ τ c (finitePlace p) = 0 ↔ hit a b (z:ℚ_[p]) := by
  obtain ⟨u,hu,H⟩ := e
  let ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p] := τ (finitePlace p)
  have m := local_selmer ψ d t j H (K := ℚ_[p]) ι
  rw [hu,map_intCast] at m
  exact (eq_zero_iff _).trans m

include d t j in
set_option maxHeartbeats 1000000 in
/-- Every quotient error admits a nonzero scalar representative. Its
comparison with every principal integer row is the local abscissa test. -/
theorem slot_read (p : ℕ) [Fact p.Prime] (y : LocalError ψ (finitePlace p)) :
    ∃ x : ℚ_[p], x ≠ 0 ∧ ∀ (z : ℤ) (c : rawKernel ψ), IntRow ψ η z c →
      (hit a b (x*z) ↔ y = diagonal ψ τ c (finitePlace p)) := by
  let K := ℚ_[p]
  have h := base_read ψ.dual ℚ_[p] (ψ.degree_dual.trans d) t
  change read_here (a := a) (b := b) (V := W) (K := ℚ_[p]) (ψ.dual.baseChange ℚ_[p]).dual at h
  have k : (ψ.dual.baseChange ℚ_[p]).dual = ψ.baseChange ℚ_[p] := by
    change (ψ.dual.map (algebraMap ℚ ℚ_[p])).dual = _
    rw [Isogeny.dual_map,Isogeny.dual_dual]
  rw [k] at h
  obtain ⟨ξ,i,l⟩ := h
  let φ := ψ.baseChange ℚ_[p]
  let F := explicitCoeff1 _ _ ξ continuous_of_discreteTopology
  obtain ⟨w,rfl⟩ := mk'_surjective φ.kummerMap.range y
  obtain ⟨u,hu⟩ := kummerMap_surjective (two_unit ℚ_[p]) (.ofAdd (F w))
  have m : F w = value u := (congrArg Multiplicative.toAdd hu).symm
  refine ⟨u,u.ne_zero,?_⟩
  rintro z c ⟨v,hv,e⟩
  let V := Units.map (algebraMap ℚ ℚ_[p] : ℚ →* ℚ_[p]) v
  let ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p] := τ (finitePlace p)
  let r : rawKernel φ := ψ.kerRes ι c
  have n : F r = value V := two_restrict (K := ℚ_[p]) ι ψ j i c v e
  have vn : (V:ℚ_[p]) = z := by
    change algebraMap ℚ ℚ_[p] v.val = _
    rw [hv,map_intCast]
  have sub : F (w-r) = value (u*V) := by
    have neg : -r = r := (neg_eq_iff_add_eq_zero.mpr (by
      have k := h1_killed φ ((local_degree ψ _).trans d) r; rw [two_smul] at k; exact k))
    rw [sub_eq_add_neg,neg,map_add,m,n];simp [value]
  change hit a b ((u:ℚ_[p])*z) ↔ mk' φ.kummerMap.range w = mk' φ.kummerMap.range r
  rw [← sub_eq_zero,← map_sub (mk' φ.kummerMap.range) w r, mk'_apply,eq_zero_iff]
  constructor
  · rintro ⟨v',hv',P,hP⟩
    have ev : v' = u*V := Units.ext (by rw [hv',Units.val_mul,vn])
    subst v'
    exact ⟨P,(explicitCoeff1_bijective _ _ i).injective ((l P).trans (hP.trans sub.symm))⟩
  · rintro ⟨P,hP⟩
    exact ⟨u*V,by rw [Units.val_mul,vn],P,(l P).symm.trans ((congrArg F hP).trans sub)⟩

end
end CasselsRelations.Arith
