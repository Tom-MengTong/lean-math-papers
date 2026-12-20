module

public import CasselsArithmetic.Defect
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Orthogonality

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open QuotientAddGroup

section
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (P : A →+ B →+ C) (U : AddSubgroup A) (V : AddSubgroup B)
  (h : ∀ x ∈ U, ∀ y ∈ V, P x y = 0)

/-- A local error is taken modulo the Kummer subgroup on the left.
The arguments on the right are restricted to the dual local condition. -/
def localFactor (P : A →+ B →+ C) (U : AddSubgroup A) (V : AddSubgroup B)
    (h : ∀ x ∈ U, ∀ y ∈ V, P x y = 0) : A ⧸ U →+ V →+ C :=
  lift U (P.compl₂ V.subtype) (by
    intro x hx
    apply AddMonoidHom.mem_ker.mpr
    ext y
    exact h x hx _ y.property)

theorem localFactor_mk (x : A) (y : V) :
    localFactor P U V h x y = P x y.val := rfl

theorem extend_character (k : ∀ y : B, (2:ℕ) • y = 0) (f : V →+ C) :
    ∃ g : B →+ C, g.comp V.subtype = f := by
  let _ := AddCommGroup.zmodModule k
  let _ := AddCommGroup.zmodModule (fun y : V =>
    show (2:ℕ) • y = 0 from Subtype.ext (k y.val))
  let i := V.subtype.toZModLinearMap 2
  obtain ⟨r,e⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext h))
  refine ⟨f.comp r.toAddMonoidHom,?_⟩
  ext y
  exact congrArg f (LinearMap.congr_fun e y)

/-- No dimension formula is used for surjectivity. Injectivity would
require the two Kummer conditions to be exact annihilators. -/
theorem localFactor_onto (k : ∀ y : B, (2:ℕ) • y = 0) (s : Function.Surjective P) :
    Function.Surjective (localFactor P U V h) := by
  intro f
  obtain ⟨g,e⟩ := extend_character V k f
  obtain ⟨x,rfl⟩ := s g
  exact ⟨x,e⟩
end

variable {K : Type} [Field K] {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2)

include d in
theorem h1_killed (x : H1 (AbsoluteGaloisGroup K) (ofIsogeny ψ).KerCoeff) :
    (2:ℕ) • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    have e : (2:ℕ) • z = 0 := by
      apply Subtype.ext
      ext σ : 1
      rw [two_smul]
      have t := ψ.degree_nsmul_kerCoeff_eq_zero (z.val σ)
      rw [d,two_smul] at t
      exact t
    exact (map_nsmul (H1pi _ _) 2 z).symm.trans (by rw [e,map_zero])

end
end CasselsRelations.Arith
