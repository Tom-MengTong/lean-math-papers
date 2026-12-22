import NYKummer
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Good reduction of the actual equation outside a finite level.
A denominator condition on the discriminant and its inverse suffices. -/
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
noncomputable section
namespace FourSelmer.Old

lemma good {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (E : WeierstrassCurve K)
    [h : E.IsIntegral R] (v : IsUnit (E.integralModel R).Δ) : E.HasGoodReduction R := by
  have d : valuation K (maximalIdeal R) E.Δ = 1 := by
    rw [←integralModel_Δ_eq R E]
    exact ((maximalIdeal R).valuation_eq_one_iff_notMem.trans IsLocalRing.notMem_maximalIdeal).mpr v
  have : E.IsMinimal R := by
    refine ⟨?_⟩
    constructor
    · simpa only [one_smul] using h
    intro C _ _
    dsimp only
    rw [one_smul]
    change (valuation_Δ_aux R (C • E)).val ≤ (valuation_Δ_aux R E).val
    rw [valuation_Δ_aux_eq_of_isIntegral R E,d]
    exact (valuation_Δ_aux R (C • E)).property
  exact ⟨d⟩

variable {p : ℕ} [Fact p.Prime]

lemma lift_rat (q : ℚ) (d : ¬p ∣ q.den) :
    ∃ x : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] x = algebraMap ℚ ℚ_[p] q := by
  refine ⟨⟨(q:ℚ_[p]), Padic.norm_rat_le_one d⟩,?_⟩
  exact (map_ratCast (algebraMap ℚ ℚ_[p]) q).symm.trans (by rw [Rat.cast_id])

theorem reduction (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : ¬p ∣ E.a₁.den) (b : ¬p ∣ E.a₂.den) (c : ¬p ∣ E.a₃.den)
    (d : ¬p ∣ E.a₄.den) (f : ¬p ∣ E.a₆.den) (z : ¬p ∣ (E.Δ⁻¹).den) :
    (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p] := by
  let F := E.baseChange ℚ_[p]
  have : F.IsIntegral ℤ_[p] := isIntegral_of_exists_lift _
    (lift_rat _ a) (lift_rat _ b) (lift_rat _ c) (lift_rat _ d) (lift_rat _ f)
  apply good
  obtain ⟨x,hx⟩ := lift_rat _ z
  refine isUnit_iff_exists_inv.mpr ⟨x,?_⟩
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [map_mul,integralModel_Δ_eq,hx,map_one]
  change (E.map (algebraMap ℚ ℚ_[p])).Δ * _ = _
  rw [map_Δ,←map_mul,mul_inv_cancel₀ E.isUnit_Δ.ne_zero,map_one]

#print axioms reduction
end FourSelmer.Old
