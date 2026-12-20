module

public import CasselsArithmetic.SignedFixed

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

omit [(E r B).IsElliptic] in
theorem origin (r : Row) (D : ℕ) [(E r D).IsElliptic] :
    (E r D).toAffine.Nonsingular 0 0 := by
  apply equation_iff_nonsingular.mp
  rw [equation_iff];simp [E,model]

theorem vertical (r : Row) (D : ℕ) :
    (E r D).toAffine.polynomialY.evalEval 0 0 = 0 := by
  rw [evalEval_polynomialY_zero];rfl

abbrev T (r : Row) (D : ℕ) [(E r D).IsElliptic] :=
  (E r D).twoTorsionCoeff (origin r D) (vertical r D)

def root (_ : Good r D) (hg : g^2 = 5) : (E r D).TorsionCoeff 2 :=
  ⟨(E r D).pointCoeffEquiv (pointAt (source_root r D g hg)), by
    rw [AddSubgroup.torsionBy.nsmul_iff,← map_nsmul,two_smul,pointAt_twice,map_zero]⟩

omit [(E r B).IsElliptic]
theorem nonzero : root h hg ≠ 0 := by
  intro e
  have l : (E r D).pointCoeffEquiv (pointAt (source_root r D g hg)) = 0 :=
    congrArg Subtype.val e
  exact pointAt_ne _ ((E r D).pointCoeffEquiv.injective (l.trans (map_zero _).symm))

theorem move (σ : AbsoluteGaloisGroup ℚ) :
    σ • root h hg = root h (mapped_label hg σ) := by
  apply Subtype.ext
  rw [coe_smul_torsionCoeff]
  simp [root,pointAt,smul_pointCoeffEquiv,Point.map_some,sourceX,map_ofNat]

theorem separate : root h hg ≠ root h (opposite_label hg) := by
  intro e
  have t := congrArg Subtype.val e
  simp only [root,pointAt,AddEquiv.apply_eq_iff_eq,Point.some.injEq] at t
  have q := t.1
  unfold sourceX at q
  have m : 4*g*(r.N:Closure)*D = 0 := by linear_combination q
  have ng : g ≠ 0 := by intro v;rw [v] at hg;norm_num at hg
  have nn : (r.N:Closure) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp h.n
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ng) nn)
    (by exact_mod_cast h.d.ne')) m

omit [(E r D).IsElliptic] in
theorem twice (z : (E r D).TorsionCoeff 2) : z+z = 0 := by
  rw [← two_smul ℕ]
  exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp z.property)

theorem not_T : root h hg ≠ T r D := by
  intro e
  have t := congrArg Subtype.val e
  change (E r D).pointCoeffEquiv (pointAt _) =
    ((E r D).twoTorsionCoeff (origin r D) (vertical r D)).val at t
  rw [coe_twoTorsionCoeff,basePointCoeff_some,AddEquiv.apply_eq_iff_eq,pointAt] at t
  erw [Point.some.injEq] at t
  exact (h.roots_ne hg).1 (t.1.trans (map_zero _))

theorem root_sum : root h hg + root h (opposite_label hg) = T r D := by
  rcases Twist.span_four ((E r D).natCard_torsionCoeff (two_unit ℚ)) (twice _)
    (nonzero h hg) (nonzero h (opposite_label hg)) (separate h hg) (T r D)
    with e|e|e|e
  · exact (twoTorsionCoeff_ne_zero _ _ _ e).elim
  · exact (not_T h hg e.symm).elim
  · exact (not_T h (opposite_label hg) e.symm).elim
  exact e.symm

end Signed
end
end CasselsRelations.Arith
