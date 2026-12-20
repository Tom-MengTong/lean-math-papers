module

public import CasselsArithmetic.LocalBoundary
public import CasselsArithmetic.LocalFactor

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

/-- Choose an additive lift on a subgroup whose elements lift individually.
The domain of f can have infinite dimension. -/
theorem section_on_binary {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (k : ∀ a : A, (2:ℕ) • a = 0) (S : AddSubgroup B)
    (h : ∀ x : S, ∃ a, f a = x.val) :
    ∃ g : S →+ A, ∀ x, f (g x) = x.val := by
  let _ := AddCommGroup.zmodModule k
  let _ := AddCommGroup.zmodModule (fun x : f.range => show (2:ℕ) • x = 0 by
    obtain ⟨a,rfl⟩ := f.rangeRestrict_surjective x
    rw [← map_nsmul, k, map_zero])
  let t := f.rangeRestrict.toZModLinearMap 2
  obtain ⟨r,e⟩ := t.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.rangeRestrict_surjective)
  let j : S →+ f.range := S.subtype.codRestrict f.range h
  refine ⟨r.toAddMonoidHom.comp j,fun x => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun e (j x))

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

omit [W.IsElliptic] [V.IsElliptic] in
include d in
theorem rawMiddle_two (z : rawMiddle ψ) : (2:ℕ) • z = 0 := by
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    have e : (2:ℕ) • c = 0 := by
      apply Subtype.ext
      ext σ : 1
      rw [two_smul]
      have t := AddSubgroup.torsionBy.nsmul (c.val σ)
      have u : (2:ℕ) • c.val σ = 0 := (congrArg (fun n : ℕ => n • c.val σ) d).symm.trans t
      rw [two_smul] at u
      exact u
    exact (map_nsmul (H1pi _ _) 2 c).symm.trans (by rw [e,map_zero])

include d in
theorem section_of_top (h : liftDomain ψ τ = ⊤) :
    ∃ s : ψ.dual.selmerGroup (L := Loc) τ →+ rawMiddle ψ, ∀ x, rawOut ψ (s x) = x.val :=
  section_on_binary (rawOut ψ) (rawMiddle_two ψ d) _ fun x =>
    show x ∈ liftDomain ψ τ by rw [h]; trivial

end
end CasselsRelations.Arith
