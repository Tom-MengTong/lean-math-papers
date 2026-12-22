import FormLaw
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open LinearMap Module FourSelmer.Flip
noncomputable section
namespace FourSelmer.Raw
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

lemma ann {A : Type} [AddCommMonoid A] [Module F A] [FiniteDimensional F Y] (B : A →ₗ[F] Dual F Y) :
    (ker B.flip).dualAnnihilator = range B := by
  rw [← dualCoannihilator_range_eq_ker_flip, Subspace.dualCoannihilator_dualAnnihilator_eq]

lemma section_on_range {Z : Type} [AddCommGroup Z] [Module F Z] (A : X →ₗ[F] Z) :
    ∃ g : Z →ₗ[F] X, ∀ z ∈ range A, A (g z) = z := by
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨g,hg⟩ := s.exists_extend
  refine ⟨g, fun z hz => ?_⟩
  let w : range A := ⟨z,hz⟩
  rw [show g z = s w from DFunLike.congr_fun hg w]
  exact congrArg Subtype.val (show A.rangeRestrict (s w) = w from DFunLike.congr_fun hs w)

open FourSelmer.Reduction
variable (U : forms F X) (R : Y →ₗ[F] Dual F X)
abbrev residual := R.flip.comp (ker U.val).subtype
abbrev K := ker (residual U R).flip

lemma compatible [FiniteDimensional F X] (y : Y) :
    y ∈ K U R ↔ R y ∈ range U.val := by
  have hs : U.val.flip = U.val := by ext x z; exact polar U _ _
  rw [← ann U.val, hs, Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h x hx => DFunLike.congr_fun (show (residual U R).flip y = 0 from h) ⟨x,hx⟩
  · intro h
    rw [K, mem_ker]
    ext x
    exact h x.val x.property

lemma lift [FiniteDimensional F X] :
    ∃ T : Y →ₗ[F] X, ∀ y ∈ K U R, U.val (T y) = R y := by
  obtain ⟨g,hg⟩ := section_on_range U.val
  exact ⟨g.comp R, fun y hy => hg _ ((compatible U R y).mp hy)⟩

def shift (T : Y →ₗ[F] X) : forms F Y :=
  ⟨-(T.dualMap.comp (U.val.comp T)), fun y => show -(U.val (T y) (T y)) = 0 by rw [U.property (T y), neg_zero]⟩

abbrev full (V : forms F Y) :=
  {w : X × Y // U.val w.1 = R w.2 ∧ R.flip w.1 = V.val w.2}

variable [FiniteDimensional F X] (V : forms F Y) (T : Y →ₗ[F] X)
  (ht : ∀ y ∈ K U R, U.val (T y) = R y)

omit [FiniteDimensional F X] in
include ht in
lemma reduced_eq [FiniteDimensional F Y] (y : K U R) :
    y ∈ ker (restrictForm (residual U R).flip (V + shift U T)).val ↔
    V.val y.val - R.flip (T y.val) ∈ range (residual U R) := by
  have eq := ann (residual U R)
  apply Iff.trans _ (show (V.val y.val - R.flip (T y.val) ∈ (K U R).dualAnnihilator) ↔ _ from
    Iff.of_eq (congrArg (fun W : Submodule F (Dual F Y) => V.val y.val - R.flip (T y.val) ∈ W) eq))
  apply Iff.trans (mem_ker : y ∈ ker (restrictForm (residual U R).flip (V + shift U T)).val ↔ _)
  apply Iff.trans _ ((K U R).mem_dualAnnihilator _).symm
  have e (z : Y) (hz : z ∈ K U R) :
      (V.val y.val - R.flip (T y.val)) z =
      (restrictForm (residual U R).flip (V + shift U T)).val y ⟨z,hz⟩ := by
    change V.val y.val z - R z (T y.val) = V.val y.val z + -U.val (T y.val) (T z)
    rw [sub_eq_add_neg, polar U (T y.val) (T z), ht z hz]
  constructor
  · intro h z hz; rw [e z hz,h]; rfl
  · intro h
    ext z
    exact (e z.val z.property).symm.trans (h _ z.property)

#print axioms reduced_eq
end FourSelmer.Raw
