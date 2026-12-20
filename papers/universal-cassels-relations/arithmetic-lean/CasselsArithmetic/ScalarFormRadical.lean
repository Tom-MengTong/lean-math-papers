module

public import CasselsArithmetic.ScalarFormCriterion
public import CasselsArithmetic.ScalarFormProfile
public import CasselsArithmetic.ScalarFormPresentation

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
open Isogeny.Hom (ofIsogeny)
variable {n : ℕ} (p : Vec n →ₗ[F] (J → F))

omit [Fintype I] in
/-- In any coordinates for the right kernel, the radical consists
precisely of the primary classes coming from the pure two-Selmer space. -/
theorem radical (ip : Function.Injective p)
    (hp : ∀ w, passes D q w 0 0 ↔ ∃ x, p x = w) :
    let _ : (X).IsElliptic := (G₀).elliptic.2
    ∃ L : Alt n, Realizes (b t.ref) D τ q p L ∧
      ∀ x, L.val x = 0 ↔ p x ∈ LinearMap.range (primary t s) := by
  let _ : (X).IsElliptic := (G₀).elliptic.2
  let _ : (Y).IsElliptic := (G₀).elliptic.1
  dsimp only
  obtain ⟨ψ,d,_⟩ := (G₀).pure (L := Loc) τ
  change Isogeny (X).toAffine (Y).toAffine at ψ
  obtain ⟨ξ,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans (ψ.degree_dual.trans d))
    (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨m,r,e,w⟩ := right (G₀) (t.cert t.ref) t.adm (t.cv t.ref) s p ip hp ψ d ξ j (τ:=τ)
  have z : obstruction ψ τ d (connecting ψ.dual (L := Loc) τ (rationalT (b t.ref) D)) = 0 :=
    (obstruction_exact ψ τ d _).mpr ⟨middle ψ (L := Loc) τ d (rationalT (b t.ref) D),
      middle_image ψ (L := Loc) τ d (rationalT (b t.ref) D)⟩
  have sur := onto_marks (A := Vec n) (B := ψ.dual.selmerGroup (L := Loc) τ)
    (C := ShaDefect ψ τ d) (obstruction ψ τ d) (obstruction_onto ψ τ d) m _
      (connecting_twice ψ.dual (L := Loc) τ (G₀).only_two.2) z e w
  have exactness := (shaForm_injective_iff ψ τ d (real_full (G₀) ψ d)).mp
    (Balance.perfect (G₀) (t.cert t.ref) t.adm (t.cv t.ref) s τ ψ d)
  have rad := (tateMatrix_kernel ψ τ d (real_full (G₀) ψ d) m sur).mp exactness
  refine ⟨_,profile (G₀) p ψ d ξ j m r,fun x => ?_⟩
  obtain ⟨u,hu,v⟩ := r x
  exact (rad x).trans ((obstruction_test (G₀) ψ τ d ξ j _).trans
    (by rw [v]; exact criterion t s (p x) ((hp _).mpr ⟨x,rfl⟩) hu))

end ScalarForm
end
end CasselsRelations.Arith
