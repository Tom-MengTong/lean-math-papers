module

public import CasselsArithmetic.RationalTwo
public import CasselsArithmetic.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.KummerComparison

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open TauCeti Isogeny.Hom ContCohomology
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
variable {ι : Type} {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra ℚ (L i)]
variable (φ : Isogeny W.toAffine V.toAffine)
    (τ : ∀ i, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (L i))

def connecting (U : V.toAffine.Point) : φ.selmerGroup τ :=
  ⟨φ.kummerMap U,φ.kummerMap_mem_selmerGroup τ U⟩

def middle (d : φ.degree = 2) (T : W.toAffine.Point) : W.selmerGroup τ φ.degree :=
  let hu : IsUnit (φ.degree : ℚ) := by rw [d];exact two_unit ℚ
  ⟨W.kummerMap _ hu T,W.kummerMap_mem_selmerGroup τ hu T⟩

theorem middle_image (d : φ.degree = 2) (T : W.toAffine.Point) :
    φ.selmerGroupTorsionToDual τ (middle φ τ d T) = connecting φ.dual τ T := by
  apply Subtype.ext
  rw [Isogeny.coe_selmerGroupTorsionToDual]
  exact φ.explicitCoeff1_torsionCoeffToDualKerCoeff_kummerMap
    (by rw [d];exact two_unit ℚ) T

variable {T : W.toAffine.Point} {U : V.toAffine.Point}
    (d : φ.degree = 2) (t : OnlyTwo (W := W) T) (u : OnlyTwo (W := V) U)

include u in
theorem connecting_twice : connecting φ τ U + connecting φ τ U = 0 := by
  apply Subtype.ext
  change φ.kummerMap U + φ.kummerMap U = 0
  rw [← _root_.map_add,u.2.1,map_zero]

omit [V.IsElliptic] in
include t d in
theorem middle_twice : middle φ τ d T + middle φ τ d T = 0 := by
  apply Subtype.ext
  let hu : IsUnit (φ.degree : ℚ) := by rw [d]; exact two_unit ℚ
  change W.kummerMap _ hu T + W.kummerMap _ hu T = 0
  rw [← _root_.map_add,t.2.1,map_zero]

include d u in
theorem left_kernel :
    (φ.selmerGroupToTorsion τ).ker = pairSub (connecting φ τ U) (connecting_twice φ τ u) := by
  ext x
  rw [AddMonoidHom.mem_ker,φ.selmerGroupToTorsion_eq_zero_iff]
  change _ ↔ x = 0 ∨ x = connecting φ τ U
  constructor
  · rintro ⟨Q,e,rfl'⟩
    have eq := φ.pointMap_pointMap_dual Q
    rw [e,(ofIsogeny φ).pointMap_zero,d,two_smul] at eq
    rcases u.2.2 Q eq.symm with rfl|rfl
    · rw [map_zero] at rfl'
      exact Or.inl (Subtype.ext rfl'.symm)
    · exact Or.inr (Subtype.ext rfl'.symm)
  · rintro (rfl|rfl)
    · exact ⟨0,(ofIsogeny φ.dual).pointMap_zero,map_zero _⟩
    · exact ⟨U,kills_mark φ.dual (φ.degree_dual.trans d) u,rfl⟩

def PureSequence (d : φ.degree = 2) (t : OnlyTwo (W := W) T) (u : OnlyTwo (W := V) U) : Prop :=
    let i := φ.selmerGroupToTorsion τ
    let j := φ.selmerGroupTorsionToDual τ
    let b := middle φ τ d T
    let hb := middle_twice φ τ d t
    let p := pureProjection j b hb
    connecting φ τ U ≠ 0 ∧
      i.ker = pairSub (connecting φ τ U) (connecting_twice φ τ u) ∧
      j b = connecting φ.dual τ T ∧ j b ≠ 0 ∧
      Function.Injective (pureInclusion i b hb) ∧
      Function.Exact (pureInclusion i b hb) p.rangeRestrict ∧
      Function.Surjective p.rangeRestrict

include d t u in
theorem marked_sequence : PureSequence φ τ d t u := by
  have n : φ.selmerGroupTorsionToDual τ (middle φ τ d T) ≠ 0 := by
    rw [middle_image]
    intro e
    exact nonzero_isogeny_class φ.dual (φ.degree_dual.trans d) u t (congrArg Subtype.val e)
  exact ⟨fun e => nonzero_isogeny_class φ d t u (congrArg Subtype.val e),
    left_kernel φ τ d u,middle_image φ τ d T,n,
    reduced_exact _ _ _ (middle_twice φ τ d t)
      (φ.exact_selmerGroupToTorsion_selmerGroupTorsionToDual τ) n⟩

/-- The sequence with X in the middle starts with the dual isogeny.
The last term is the image in the reduced dual Selmer group. -/
theorem Good.pure {r : Row} {D : ℕ} (h : Good r D) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.smoothSource
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (target r D).toAffine (source r D).toAffine,
      ∃ d : ψ.degree = 2,
        PureSequence (W := Xcurve r D) (V := model (coeffA r D) (coeffB r D)) ψ τ d
          (T := rationalT r D) (U := torsionT (coeffA r D) (coeffB r D))
          h.only_two.2 h.only_two.1 := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.smoothSource
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,deg,_⟩ := h.quotient
  let _ : (source r D).IsElliptic := h.smoothSource
  let _ : (target r D).IsElliptic := h.elliptic.2
  have x := ψ.degree_dual.trans deg
  exact ⟨ψ.dual,x,marked_sequence (W := Xcurve r D) (V := model (coeffA r D) (coeffB r D)) ψ.dual τ x h.only_two.2 h.only_two.1⟩

end
end CasselsRelations.Arith
