module

public import CasselsArithmetic.ClearDenominator
public import CasselsArithmetic.GoodKummer
public import CasselsArithmetic.PadicMultiples

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ValuativeRel Filter

theorem Cleared.rat {x : ℚ} {p : ℕ} [Fact p.Prime] (h : Cleared p x) :
    ∃ y : 𝒪[ℚ_[p]], algebraMap 𝒪[ℚ_[p]] ℚ_[p] y = algebraMap ℚ ℚ_[p] x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  exact h.localize (IsScalarTower.toAlgHom ℤ ℚ ℚ_[p]) (AlgHom.id ℤ ℚ_[p]) rfl

/-- At almost all primes the displayed model is itself a good model.
No change of Weierstrass coordinates is needed. -/
theorem cofinite_good (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∀ᶠ p : Nat.Primes in cofinite, letI : Fact p.val.Prime := ⟨p.property⟩
      ∃ _ : WeierstrassCurve.IsIntegral 𝒪[ℚ_[p.val]] (W⁄ℚ_[p.val]),
        (integralModel 𝒪[ℚ_[p.val]] (W⁄ℚ_[p.val])).IsElliptic := by
  filter_upwards [eventually_cleared W.a₁, eventually_cleared W.a₂,
    eventually_cleared W.a₃, eventually_cleared W.a₄, eventually_cleared W.a₆,
    eventually_cleared W.Δ⁻¹] with p h1 h2 h3 h4 h6 hd
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨a,ha⟩ := h1.rat
  obtain ⟨b,hb⟩ := h2.rat
  obtain ⟨c,hc⟩ := h3.rat
  obtain ⟨d,hd'⟩ := h4.rat
  obtain ⟨e,he⟩ := h6.rat
  obtain ⟨u,hu⟩ := hd.rat
  have hi : WeierstrassCurve.IsIntegral 𝒪[ℚ_[p.val]] (W⁄ℚ_[p.val]) :=
    ⟨⟨⟨a,b,c,d,e⟩,WeierstrassCurve.ext ha.symm hb.symm hc.symm hd'.symm he.symm⟩⟩
  refine ⟨hi,⟨IsUnit.of_mul_eq_one u ?_⟩⟩
  apply (FaithfulSMul.algebraMap_injective 𝒪[ℚ_[p.val]] ℚ_[p.val])
  rw [map_mul, integralModel_Δ_eq,hu, map_one]
  change (W.map (algebraMap ℚ ℚ_[p.val])).Δ * _ = _
  rw [map_Δ, ← map_mul, mul_inv_cancel₀ (WeierstrassCurve.IsElliptic.isUnit (W := W)).ne_zero, map_one]

end
end CasselsRelations.Arith
