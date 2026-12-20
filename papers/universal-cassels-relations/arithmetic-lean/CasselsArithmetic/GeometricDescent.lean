module

public import CasselsArithmetic.GeometricCoeffs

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

def Displays (A B : WeierstrassCurve L) (p q : Fraction L) : Prop :=
  ∃ φ : Isogeny A.toAffine B.toAffine,
    φ.pullback (AdjoinRoot.of B.toAffine.polynomial Polynomial.X) = value A p ∧
    φ.pullback (AdjoinRoot.root B.toAffine.polynomial) = value A q

theorem displays {A B : WeierstrassCurve L} (φ : Isogeny A.toAffine B.toAffine) :
    ∃ p q, Displays A B p q := by
  obtain ⟨p,h⟩ := components A (φ.pullback (AdjoinRoot.of B.toAffine.polynomial Polynomial.X))
  obtain ⟨q,e⟩ := components A (φ.pullback (AdjoinRoot.root B.toAffine.polynomial))
  exact ⟨p,q,φ,h,e⟩

theorem descent [Algebra K L] [IsGalois K L] (A B : WeierstrassCurve K)
    {p q : Fraction L} (h : Displays (A⁄L) (B⁄L) p q)
    (hs : ∀ σ : L ≃ₐ[K] L, ∀ z ∈ data p ∪ data q, σ z = z) :
    Nonempty (Isogeny A.toAffine B.toAffine) := by
  obtain ⟨φ,hx,hy⟩ := h
  have e : ∀ σ : L ≃ₐ[K] L, φ.galoisConj A B σ = φ := by
    intro σ
    apply Isogeny.ext
    rw [Isogeny.galoisConj_pullback]
    apply CoordinateRing.algHom_ext
    · rw [CoordinatePullback.galoisConj_apply,coordinateRingGaloisAction_of,
        map_X,hx,fixed_value _ _ _ (fun z h => hs σ z (Finset.mem_union_left _ h))]
    rw [CoordinatePullback.galoisConj_apply,coordinateRingGaloisAction_root,
      hy,fixed_value _ _ _ (fun z h => hs σ z (Finset.mem_union_right _ h))]
  exact ((Isogeny.existsUnique_map_eq_iff_galoisFixed A B φ).mpr e).exists.nonempty

end Geometric
end
end CasselsRelations.Arith
