module

public import CasselsArithmetic.PlaneNaturality
public import CasselsArithmetic.UniqueTransport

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
/-- The isomorphism is forced by the scalar readings. -/
theorem selmer_isometry :
    ∃! u : U ≃+ V, (∀ x, R x = T (u x)) ∧ ∀ x y, P x y = Q (u x) (u y) := by
  obtain ⟨u,hu,uniq⟩ := match_readings R T (readSel_inj ψ.dual τ ξ i)
    (readSel_inj χ.dual τ η j) (image_eq h k a c b v w τ ψ χ d e ξ η i j)
  exact ⟨u,⟨hu,fun x y => tate_eq h k a c b v w τ ψ χ d e ξ η i j x y _ _ (hu x) (hu y)⟩,
    fun t ht => uniq t ht.1⟩

set_option maxHeartbeats 1000000 in
theorem obstruction_iff (x : U) (y : V) (m : R x = T y) :
    obstruction ψ τ d x = 0 ↔ obstruction χ τ e y = 0 := by
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq (5:Closure) (show 0 < 2 by decide)
  rw [obstruction_test h ψ τ d ξ i,obstruction_test k χ τ e η j,
    m,common_lift_space h k hg a c b v w τ]

set_option maxHeartbeats 1400000 in
/-- The isometry descends to the actual Sha subquotients. It is unique
with the indicated compatibility, with no assumption on finiteness. -/
theorem sha_isometry (u : U ≃+ V) (hu : ∀ x, R x = T (u x)) :
    ∃! q : ShaDefect ψ τ d ≃+ ShaDefect χ τ e,
      (∀ x, q (obstruction ψ τ d x) = obstruction χ τ e (u x)) ∧
      ∀ x y, shaForm ψ τ d (real_full h ψ d) x y =
        shaForm χ τ e (real_full k χ e) (q x) (q y) := by
  obtain ⟨q,hq,uniq⟩ := @match_quotients (ShaDefect ψ τ d) (ShaDefect χ τ e) ↥(U)
    inferInstance inferInstance inferInstance (obstruction ψ τ d)
    ((obstruction χ τ e).comp u.toAddMonoidHom) (obstruction_onto ψ τ d)
    ((obstruction_onto χ τ e).comp u.surjective)
    (by intro x; exact obstruction_iff h k a c b v w τ ψ χ d e ξ η i j x (u x) (hu x))
  have eval (x : U) : q (obstruction ψ τ d x) = obstruction χ τ e (u x) := hq x
  refine ⟨q,⟨eval,?_⟩,fun t ht => uniq t ht.1⟩
  intro x y
  obtain ⟨x,rfl⟩ := obstruction_onto ψ τ d x
  obtain ⟨y,rfl⟩ := obstruction_onto ψ τ d y
  rw [eval,eval,shaForm_eval,shaForm_eval]
  exact tate_eq h k a c b v w τ ψ χ d e ξ η i j _ _ _ _ (hu x) (hu y)

end Plane
end
end CasselsRelations.Arith
