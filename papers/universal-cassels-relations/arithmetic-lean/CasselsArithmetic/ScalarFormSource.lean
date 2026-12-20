module

public import CasselsArithmetic.DomainKernel
public import CasselsArithmetic.StatementForm

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarForm
open Primes CasselsRelations.Frame Blocks42 Atlas Coordinate GlobalTag
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable (t : Data o b D g τ) (s : Split D q l)
local notation "X" => Xcurve (b t.ref) D
local notation "Y" => model (coeffA (b t.ref) D) (coeffB (b t.ref) D)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b
local notation "G₀" => t.good t.ref
local notation "ε" => eps ∘ q

open Statement Domain
variable [(Xcurve (b t.ref) D).IsElliptic]
    [(model (coeffA (b t.ref) D) (coeffB (b t.ref) D)).IsElliptic]
    (φ : Isogeny (model (coeffA (b t.ref) D) (coeffB (b t.ref) D)).toAffine
      (Xcurve (b t.ref) D).toAffine) (d : φ.degree = 2)
local notation "T" => φ.dual.selmerGroup (L := Loc) τ

/-- The map from the opposite isogeny Selmer group to the pure space. -/
def source : T →+ V t :=
  (forget t).symm.toAddMonoidHom.comp ((Atlas.project t).comp
    ((toOrdinary τ (φ.degree_dual.trans d)).comp
      (φ.dual.selmerGroupToTorsion (L := Loc) τ)))

omit [Fintype I] in
theorem source_iff (x : V t) : x ∈ K t ↔ ∃ y : T, source t φ d y = x := by
  have e := φ.degree_dual.trans d
  obtain ⟨_,s⟩ := Flexible.indexing t.adm
  rw [Domain.mem t s]
  constructor
  · intro w
    obtain ⟨z,f,h⟩ := representative t s w
    obtain ⟨y,rfl⟩ := from_isogeny (G₀) φ.dual e z h
    exact ⟨y,(forget t).symm_apply_eq.mpr f⟩
  rintro ⟨y,rfl⟩
  let z := φ.dual.selmerGroupToTorsion (L := Loc) τ y
  change alpha t s (forget t ((forget t).symm (Atlas.project t (toOrdinary τ e z)))) = 0
  rw [AddEquiv.apply_symm_apply]
  apply vanishing
  obtain ⟨ξ,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (φ.dual.dual.natCard_kerCoeff_eq_degree.trans (φ.dual.degree_dual.trans e))
    (natCard_kummerCoeff (two_unit ℚ))
  have h := (φ.dual.exact_selmerGroupToTorsion_selmerGroupTorsionToDual
    (L := Loc) τ z).mpr ⟨y,rfl⟩
  dsimp only
  rw [toOrdinary_apply]
  exact (toTwo_read e z).trans ((projection_read (G₀) φ.dual τ e ξ i z).symm.trans
    ((congrArg (readSel (V := Y) (a := -2*coeffA (b t.ref) D)
      (b := coeffT (b t.ref) D) φ.dual.dual τ ξ) h).trans (map_zero _)))

end ScalarForm
end
end CasselsRelations.Arith
