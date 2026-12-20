module

public import CasselsArithmetic.PlaneNaturality

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
variable {r s : Row} {D : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {f : Site n I → ℕ}
  (h : Good r D) (k : Good s D)
  (a : Aligned o L f D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s) (τ : Places)
  [(model (coeffA r D) (coeffB r D)).IsElliptic]
  [(model (coeffA s D) (coeffB s D)).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (χ : Isogeny (Xcurve s D).toAffine (model (coeffA s D) (coeffB s D)).toAffine)
  (d : ψ.degree = 2) (e : χ.degree = 2)
  (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
  (η : (ofIsogeny χ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
  (i : Function.Bijective ξ) (j : Function.Bijective η)
local notation "U" => ψ.dual.selmerGroup (L := Loc) τ
local notation "V" => χ.dual.selmerGroup (L := Loc) τ
local notation "R" => readSel ψ.dual τ ξ
local notation "T" => readSel χ.dual τ η
local notation "P" => fullTate ψ τ d (right_of_real ψ τ d (real_full h ψ d))
local notation "Q" => fullTate χ τ e (right_of_real χ τ e (real_full k χ e))

include h k a c b v w d e i j

set_option maxHeartbeats 1000000 in
/-- Exact equality in the specified split coordinates. The two maps
need not be chosen together and need not span the full Selmer groups. -/
theorem matrix_eq (l : Vec n →+ U) (m : Vec n →+ V)
    (hl : ∀ x, ∃ u : ℚˣ, (u:ℚ) = scalar f 0 0 (embed L (x,0)) ∧ R (l x) = value u)
    (hm : ∀ x, ∃ u : ℚˣ, (u:ℚ) = scalar f 0 0 (embed L (x,0)) ∧ T (m x) = value u) :
    tateMatrix ψ τ d (real_full h ψ d) l = tateMatrix χ τ e (real_full k χ e) m := by
  have read (x : Vec n) : R (l x) = T (m x) := by
    obtain ⟨u,p,t⟩ := hl x
    obtain ⟨z,q,bz⟩ := hm x
    rw [t,bz,show u = z from Units.ext (p.trans q.symm)]
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact tate_eq h k a c b v w τ ψ χ d e ξ η i j _ _ _ _ (read x) (read y)

end Plane
end
end CasselsRelations.Arith
