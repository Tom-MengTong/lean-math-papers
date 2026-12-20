module

public import CasselsArithmetic.ScalarFormProfile
public import CasselsArithmetic.ScalarFormPresentation

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarForm
open Primes CasselsRelations.Frame
open Isogeny.Hom (ofIsogeny)
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => Xcurve r D
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
variable {τ : Places} {n : ℕ}
variable (b : Vec n →ₗ[F] (J → F))

include h c a v s in
/-- The plane description above gives exactly one alternating form
in any coordinates for the right kernel. -/
theorem unique [(X).IsElliptic] [(Y).IsElliptic]
    (ib : Function.Injective b) (pb : ∀ w, passes D q w 0 0 ↔ ∃ x, b x = w)
    {L M : Alt n} (g : Realizes r D τ q b L) (k : Realizes r D τ q b M) : L = M := by
  obtain ⟨ψ,d,_⟩ := h.pure (L := Loc) τ
  change Isogeny (X).toAffine (Y).toAffine at ψ
  obtain ⟨ξ,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans (ψ.degree_dual.trans d))
    (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨m,r,_⟩ := right h c a v s b ib pb ψ d ξ j (τ:=τ)
  exact Subtype.ext ((identify h b ψ d ξ j m r L g).trans
    (identify h b ψ d ξ j m r M k).symm)

end ScalarForm
end
end CasselsRelations.Arith
