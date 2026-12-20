module

public import CasselsArithmetic.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic

@[expose] public section
/-! Exactness in the middle of the two unreduced Selmer sequences.
The sequence with the target curve in the middle starts with the dual.
The assertion is functorial in the family of local embeddings. -/
namespace CasselsRelations.Arith
open WeierstrassCurve TauCeti
noncomputable section
variable {r : Row} {D : ℕ}
variable {ι : Type} {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra ℚ (L i)]

theorem Good.exact_both (h : Good r D)
    (τ : ∀ i, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (L i)) :
    let _ : (source r D).IsElliptic := h.smoothSource
    let _ : (target r D).IsElliptic := h.elliptic.2
    ∃ φ : Isogeny (source r D).toAffine (target r D).toAffine,
      φ.degree = 2 ∧ φ.ker = @subgroup (coeffA r D) (coeffB r D) h.smoothSource ∧
      φ.dual.degree = 2 ∧
      Function.Exact (φ.selmerGroupToTorsion τ) (φ.selmerGroupTorsionToDual τ) ∧
      Function.Exact (φ.dual.selmerGroupToTorsion τ) (φ.dual.selmerGroupTorsionToDual τ) := by
  let _ : (source r D).IsElliptic := h.smoothSource
  let _ : (target r D).IsElliptic := h.elliptic.2
  obtain ⟨φ,deg,ker⟩ := h.quotient
  exact ⟨φ,deg,ker,φ.degree_dual.trans deg,
    φ.exact_selmerGroupToTorsion_selmerGroupTorsionToDual τ,
    φ.dual.exact_selmerGroupToTorsion_selmerGroupTorsionToDual τ⟩

end
end CasselsRelations.Arith
