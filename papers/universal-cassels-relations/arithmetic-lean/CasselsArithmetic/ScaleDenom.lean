module

public import CasselsArithmetic.CofiniteReduction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

open ValuativeRel
variable {p : ℕ} [Fact p.Prime]

theorem good_of_denominators (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (h1 : Cleared p W.a₁) (h2 : Cleared p W.a₂) (h3 : Cleared p W.a₃)
    (h4 : Cleared p W.a₄) (h6 : Cleared p W.a₆) (hd : Cleared p W.Δ⁻¹) :
    ∃ _ : WeierstrassCurve.IsIntegral 𝒪[ℚ_[p]] (W⁄ℚ_[p]),
      (integralModel 𝒪[ℚ_[p]] (W⁄ℚ_[p])).IsElliptic := by
  obtain ⟨a,ha⟩ := h1.rat
  obtain ⟨b,hb⟩ := h2.rat
  obtain ⟨c,hc⟩ := h3.rat
  obtain ⟨d,hd'⟩ := h4.rat
  obtain ⟨e,he⟩ := h6.rat
  obtain ⟨u,hu⟩ := hd.rat
  have hi : WeierstrassCurve.IsIntegral 𝒪[ℚ_[p]] (W⁄ℚ_[p]) :=
    ⟨⟨⟨a,b,c,d,e⟩,WeierstrassCurve.ext ha.symm hb.symm hc.symm hd'.symm he.symm⟩⟩
  refine ⟨hi,⟨IsUnit.of_mul_eq_one u ?_⟩⟩
  apply (FaithfulSMul.algebraMap_injective 𝒪[ℚ_[p]] ℚ_[p])
  rw [map_mul, integralModel_Δ_eq,hu, map_one]
  change (W.map (algebraMap ℚ ℚ_[p])).Δ * _ = _
  rw [map_Δ, ← map_mul, mul_inv_cancel₀ (WeierstrassCurve.IsElliptic.isUnit (W := W)).ne_zero, map_one]

theorem clear_int (x : ℤ) : Cleared p (x:ℚ) := by
  refine ⟨1,?_,?_⟩
  · exact_mod_cast (Fact.out : p.Prime).not_dvd_one
  rw [one_smul]
  exact isIntegral_intCast x

omit [Fact p.Prime] in
theorem clear_inverse (x : ℕ) (h : ¬p ∣ x) : Cleared p (x:ℚ)⁻¹ := by
  have xn : x ≠ 0 := fun e => h (e ▸ dvd_zero _)
  refine ⟨(x:ℤ),by exact_mod_cast h,?_⟩
  rw [zsmul_eq_mul,Int.cast_natCast,mul_inv_cancel₀ (by exact_mod_cast xn)]
  exact isIntegral_one

end Signed
end
end CasselsRelations.Arith
