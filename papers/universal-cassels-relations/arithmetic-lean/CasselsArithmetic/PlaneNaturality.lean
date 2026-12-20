module

public import CasselsArithmetic.PlaneImage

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

include h k a c b v w

omit [(model (coeffA r D) (coeffB r D)).IsElliptic] [(model (coeffA s D) (coeffB s D)).IsElliptic] in
/-- A profile can be realized in one marked plane iff it can be
realized in the other, with the same Brauer class at every place. -/
theorem profiles (x y : ScalarH ℚ) (C : MS.LocalBr) :
    Witness r D τ x y C ↔ Witness s D τ x y C := by
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq (5:Closure) (show 0 < 2 by decide)
  exact ⟨transport h k hg a c b v w τ,transport k h hg a b c w v τ⟩

include d e i j

theorem image_eq : (R).range = (T).range := by
  ext x
  rw [image_iff h ψ d τ ξ i,image_iff k χ e τ η j]
  exact exists_congr fun C => profiles h k a c b v w τ x x C

set_option maxHeartbeats 1100000 in
/-- The entire isogeny pairing is common in the scalar readings, even
before passing to the reduced group. -/
theorem tate_eq (x y : U) (z m : V) (hx : R x = T z) (hy : R y = T m) :
    P x y = Q z m := by
  obtain ⟨C,u⟩ := exists_witness h ψ d τ ξ i x y
  have t := (profiles h k a c b v w τ _ _ C).mp u
  rw [hx,hy] at t
  apply ZMod.toRatAddCircle_injective 2
  exact (total h ψ d τ ξ i (real_full h ψ d) x y u).sum.symm.trans
    (total k χ e τ η j (real_full k χ e) z m t).sum

end Plane
end
end CasselsRelations.Arith
