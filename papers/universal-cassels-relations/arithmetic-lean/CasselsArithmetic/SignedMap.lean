module

public import CasselsArithmetic.SignedBasis
public import CasselsArithmetic.SignedRoots

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

include h k hg in
theorem matching :
    ∃ f : (E r D).TorsionCoeff 2 →+[AbsoluteGaloisGroup ℚ] (E r B).TorsionCoeff 2,
      Function.Bijective f ∧ ∀ {j : Closure} (hj : j^2 = 5), f (root h hj) = root k hj := by
  obtain ⟨f,b,p,q⟩ := match_basis ((E r D).natCard_torsionCoeff (two_unit ℚ))
    ((E r B).natCard_torsionCoeff (two_unit ℚ)) (twice (r := r) (D := D))
    (twice (r := r) (D := B)) (nonzero h hg) (nonzero h (opposite_label hg))
    (separate h hg) (nonzero k hg) (nonzero k (opposite_label hg)) (separate k hg)
  have e {j : Closure} (hj : j^2 = 5) : f (root h hj) = root k hj := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans hg.symm) with t|t <;> subst j
    · exact p
    exact q
  have s : ∀ σ : AbsoluteGaloisGroup ℚ, ∀ z, f (σ • z) = σ • f z := by
    intro σ z
    have step {j : Closure} (hj : j^2 = 5) :
        f (σ • root h hj) = σ • f (root h hj) := by rw [move,e,e,move]
    rcases Twist.span_four ((E r D).natCard_torsionCoeff (two_unit ℚ)) (twice _)
      (nonzero h hg) (nonzero h (opposite_label hg)) (separate h hg) z with t|t|t|t <;>
      simp only [t,smul_zero,map_zero,smul_add,map_add,step]
  exact ⟨⟨⟨f,s⟩,map_zero f,map_add f⟩,b,fun hj => e hj⟩

def matchTwo (h : Good r D) (k : Good r B) (hg : g^2 = 5) := (matching h k hg).choose

theorem matchTwo_bijective : Function.Bijective (matchTwo h k hg) :=
  (matching h k hg).choose_spec.1

theorem label_match {j : Closure} (hj : j^2 = 5) :
    matchTwo h k hg (root h hj) = root k hj :=
  (matching h k hg).choose_spec.2 hj

theorem match_T : matchTwo h k hg (T r D) = T r B := by
  rw [← root_sum h hg,map_add,label_match,label_match,root_sum]

end Signed
end
end CasselsRelations.Arith
