module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti
namespace Geometric
open Polynomial
open scoped Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L]
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

/-- A pair of polynomials represents one coordinate of an isogeny.
Keeping the polynomials independent of the ground curve lets us
descend through an intermediate field. -/
structure Fraction (L : Type) [Field L] where
  num : L[X][Y]
  den : L[X][Y]

def value (W : WeierstrassCurve L) (p : Fraction L) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    (Affine.CoordinateRing.mk _ p.num) /
  algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    (Affine.CoordinateRing.mk _ p.den)

theorem components (W : WeierstrassCurve L) (z : W.toAffine.FunctionField) :
    ∃ p, z = value W p := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) z
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective b
  exact ⟨⟨p,q⟩,rfl⟩

/-- Both levels of coefficients, as in Tau Ceti's
exists_finset_functionFieldGaloisAction_eq_self. -/
def coeffs (r : L[X][Y]) : Finset L :=
  r.support.biUnion fun i => (r.coeff i).support.image (r.coeff i).coeff

def data (c : Fraction L) : Finset L := coeffs c.num ∪ coeffs c.den

theorem fixed (p : L[X][Y]) (σ : L →+* L) (h : ∀ z ∈ coeffs p, σ z = z) :
    p.map (mapRingHom σ) = p := by
  ext i j
  rw [coeff_map,coe_mapRingHom,coeff_map]
  by_cases e : (p.coeff i).coeff j = 0
  · rw [e,map_zero]
  exact h _ (Finset.mem_biUnion.mpr ⟨i,mem_support_iff.mpr
    (fun a => e (by rw [a,coeff_zero])),Finset.mem_image.mpr ⟨j,mem_support_iff.mpr e,rfl⟩⟩)

theorem fixed_value [Algebra K L] (W : WeierstrassCurve K) (p : Fraction L)
    (σ : L ≃ₐ[K] L) (h : ∀ z ∈ data p, σ z = z) :
    W.functionFieldGaloisAction σ (value (W⁄L) p) = value (W⁄L) p := by
  rw [value,map_div₀,functionFieldGaloisAction_algebraMap_mk,
    functionFieldGaloisAction_algebraMap_mk,
    fixed p.num (σ : L →+* L) (fun z hz => h z (Finset.mem_union_left _ hz)),
    fixed p.den (σ : L →+* L) (fun z hz => h z (Finset.mem_union_right _ hz))]

end Geometric
end
end CasselsRelations.Arith
