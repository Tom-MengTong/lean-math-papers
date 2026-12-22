import CVRep
import ZWBits

/-! Evaluate a cubic-algebra square class at a rational root by
specializing the factor-field component of TauCeti's descent map. -/
noncomputable section
open WeierstrassCurve TauCeti TwoDescent ContCohomology Polynomial
open CasselsRelations.Arith
namespace FourSelmer.Bridge
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] [W.toAffine.IsCharNeTwoNF]
    {e : ℚ} {f : ℚ[X]} {u : W.toAffine.Aˣ} {a : ℚˣ}
local notation "C" => SeparableClosure ℚ

omit [W.IsElliptic] in
theorem factor_at (h : W.toAffine.Nonsingular e 0) :
    ∃ (p : W.toAffine.f.Factors) (g : AdjoinRoot (p : ℚ[X]) →ₐ[ℚ] ℚ),
      g (AdjoinRoot.root (p : ℚ[X])) = e := by
  have r := (W.toAffine.equation_iff_eval_f_eq_sq e 0).mp h.1
  rw [zero_pow two_ne_zero] at r
  obtain ⟨p,w⟩ := Polynomial.Factors.exists_dvd_map (RingHom.id ℚ)
    W.toAffine.f_ne_zero (prime_X_sub_C e) (by rw [Polynomial.map_id];exact dvd_iff_isRoot.mpr r)
  rw [Polynomial.map_id] at w
  have t : (p:ℚ[X]).eval₂ (AlgHom.id ℚ ℚ).toRingHom e = 0 := dvd_iff_isRoot.mp w
  exact ⟨p,AdjoinRoot.liftAlgHom _ (AlgHom.id ℚ ℚ) e t,AdjoinRoot.liftAlgHom_root ..⟩

theorem factor_at_unit (p : W.toAffine.f.Factors)
    (g : AdjoinRoot (p:ℚ[X]) →ₐ[ℚ] ℚ) (r : g (AdjoinRoot.root (p:ℚ[X])) = e)
    (w : (u:W.toAffine.A) = AdjoinRoot.mk W.toAffine.f f) (l : f.eval e = a) :
    powerClassMap 2 (Units.map (g : AdjoinRoot (p:ℚ[X]) →* ℚ))
      (explicitFactor W p (u:W.toAffine.M)) = QuotientGroup.mk a := by
  rw [explicitFactor_mk,powerClassMap_mk]
  apply congrArg QuotientGroup.mk
  apply Units.ext
  change g (AdjoinRoot.projFactor W.toAffine.f_ne_zero W.toAffine.squarefree_f p
    (u:W.toAffine.A)) = _
  rw [w,AdjoinRoot.projFactor_mk,← AdjoinRoot.aeval_eq,← Polynomial.aeval_algHom_apply,r]
  simpa using l

local notation "idC" => AlgHom.id ℚ C
local notation "W₀" => W⁄ℚ
local notation "G" => AbsoluteGaloisGroup ℚ

set_option maxHeartbeats 900000
theorem evaluate_at (h : W.toAffine.Nonsingular e 0)
    (hT : (W₀).toAffine.Nonsingular e 0) (hψ : (W₀).toAffine.polynomialY.evalEval e 0 = 0)
    (z : H1 G (W.TorsionCoeff 2))
    (k : (u:W.toAffine.M) = cohomologicalMap W (two_unit ℚ) (Multiplicative.ofAdd z))
    (w : (u:W.toAffine.A) = AdjoinRoot.mk W.toAffine.f f) (l : f.eval e = a) :
    explicitCoeff1 _ _ ((W₀).twoTorsionCharacter hT hψ (two_unit ℚ))
      continuous_of_discreteTopology (W.torsionRes idC 2 z) = value a := by
  obtain ⟨p,g,r⟩ := factor_at h
  subst e
  have d := kummerIso_powerClassMap_explicitFactor_cohomologicalMap W p g idC
    (two_unit ℚ) (two_unit ℚ) hT hψ z
  erw [←k,factor_at_unit p g rfl w l,kummerIso_mk] at d
  exact congrArg Multiplicative.toAdd d.symm

#print axioms factor_at
#print axioms factor_at_unit
#print axioms evaluate_at
end FourSelmer.Bridge
