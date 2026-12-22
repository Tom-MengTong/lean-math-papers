import TauCeti.FieldTheory.GaloisCohomology.Kummer
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! An involution of the absolute Galois group of the rationals
acting as inversion on roots of unity. -/
open TauCeti
noncomputable section
namespace FourSelmer.RealPlace

private lemma conjugation :
    ∃ σ : AbsoluteGaloisGroup ℚ, σ*σ = 1 ∧
      ∀ z : SeparableClosure ℚ, z^4 = 1 → σ z * z = 1 := by
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv ℝ (SeparableClosure ℝ) ℂ
  let j : AbsoluteGaloisGroup ℝ := (e.trans Complex.conjAe).trans e.symm
  have ej (z) : e (j z) = starRingEnd ℂ (e z) :=
    e.apply_symm_apply _
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ := IsSepClosed.lift
  let σ := absoluteGaloisGroupMap τ j
  have a (x) : e (τ (σ x)) = starRingEnd ℂ (e (τ x)) := by
    rw [show τ (σ x) = j (τ x) from absoluteGaloisGroupMap_commutes τ j x,ej]
  refine ⟨σ,?_,fun z h => ?_⟩
  · apply AlgEquiv.ext
    intro x
    apply τ.injective
    apply e.injective
    change e (τ ((σ * σ) x)) = e (τ ((1 : AbsoluteGaloisGroup ℚ) x))
    rw [AlgEquiv.mul_apply,a,a,starRingEnd_self_apply,AlgEquiv.one_apply]
  apply τ.injective
  apply e.injective
  have v : e (τ z)^4 = 1 := by rw [←map_pow,←map_pow,h,map_one,map_one]
  change e (τ (σ z * z)) = e (τ 1)
  rw [map_mul,map_mul,a,Complex.conj_mul',Complex.norm_eq_one_of_pow_eq_one v (by decide)]
  simp

theorem invert :
    ∃ σ : AbsoluteGaloisGroup ℚ, σ*σ = 1 ∧
      ∀ z : KummerCoeff ℚ 4, σ • z + z = 0 := by
  obtain ⟨σ,t,h⟩ := conjugation
  refine ⟨σ,t,fun z => ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  have a : (↑(z.toMul.val) : SeparableClosure ℚ)^4 = 1 := by
    rw [←Units.val_pow_eq_pow_val, z.toMul.property, Units.val_one]
  exact h _ a

#print axioms invert
end FourSelmer.RealPlace
