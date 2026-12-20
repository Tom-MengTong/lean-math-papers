module

public import CasselsArithmetic.ScalarFormRestriction
public import CasselsArithmetic.DomainReference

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
local notation "G" => t.good t.ref
local notation "ε" => eps ∘ q

open Statement Domain

/-- The opposite isogeny formula on K for every index, transported back
to a single fixed two-Selmer quotient by the given markings. -/
theorem opposite (i : I) :
    let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
    let _ : (model (coeffA (b i) D) (coeffB (b i) D)).IsElliptic := (t.good i).elliptic.1
    ∃ (φ : Isogeny (model (coeffA (b i) D) (coeffB (b i) D)).toAffine
                   (Xcurve (b i) D).toAffine)
      (d : φ.degree = 2) (f : φ.dual.selmerGroup (L := Loc) τ →+ V t),
      (∀ v, v ∈ K t ↔ ∃ x, f x = v) ∧
      ∀ x y, Φ t (Pi.single i 1) (f x) (f y) = Signed.form φ τ d x y := by
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  let _ : (model (coeffA (b i) D) (coeffB (b i) D)).IsElliptic := (t.good i).elliptic.1
  dsimp only
  let u : Data o b D g τ := {t with ref := i}
  obtain ⟨φ,d,_⟩ := (t.good i).quotient
  change Isogeny (model (coeffA (b i) D) (coeffB (b i) D)).toAffine
    (Xcurve (b i) D).toAffine at φ
  let f₀ := source u φ d
  let m := change u t
  refine ⟨φ,d,m.toLinearMap.toAddMonoidHom.comp f₀,?_,?_⟩
  · intro v
    obtain ⟨a,rfl⟩ := m.surjective v
    change change u t a ∈ K t ↔ ∃ x, m (f₀ x) = m a
    rw [invariant,source_iff u φ d]
    exact exists_congr fun x => m.injective.eq_iff.symm
  intro x y
  exact (independence u t (Pi.single i 1) (f₀ x) (f₀ y)).trans (restriction u φ d x y)

end ScalarForm
end
end CasselsRelations.Arith
