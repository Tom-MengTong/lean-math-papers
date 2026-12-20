module

public import CasselsArithmetic.MixedDivision
public import CasselsArithmetic.TwistLabel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Delta Primes
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
theorem chip_inj (f : A →+ B) (i : Function.Injective f) (T x : A) :
    lineChip (f T) (f x) = lineChip T x := by
  simp only [lineChip,i.eq_iff,map_eq_zero_iff f i]

theorem signed_map {C : Type} [FunLike C A B] [AddMonoidHomClass C A B]
    (f : C) (a : F) (x : A) : f (signed a x) = signed a (f x) := by
  unfold signed
  split <;> simp

variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]

omit [CharZero K] [X.IsElliptic] in
theorem two_zero (x : X.TorsionCoeff 2) : x + x = 0 := by
  rw [← two_smul ℕ]
  exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.property)

theorem chip_weil {T : X.TorsionCoeff 2} (n : T ≠ 0) (x : X.TorsionCoeff 2) :
    X.torsionCoeffWeilPairing 2 (two_unit K) T x =
      if lineChip T x = 0 then 0 else mu2NegOne := by
  by_cases w : x = 0
  · simp [w,lineChip]
  by_cases q : x = T
  · simp [q,lineChip,torsionCoeffWeilPairing_self]
  rw [torsionCoeffWeilPairing_two_eq_mu2NegOne _ n w (Ne.symm q)]
  simp [lineChip,q,w]

theorem chip_add {T : X.TorsionCoeff 2} (n : T ≠ 0) (x y : X.TorsionCoeff 2) :
    lineChip T (x+y) = lineChip T x + lineChip T y := by
  have e := map_add (X.torsionCoeffWeilPairing 2 (two_unit K) T) x y
  rw [chip_weil n,chip_weil n,chip_weil n] at e
  have p : (mu2NegOne : KummerCoeff K 2) ≠ 0 := mu2NegOne_ne_zero
  have v := twice_zero (natCard_kummerCoeff (two_unit K)) (mu2NegOne)
  rcases binary (lineChip T (x+y)) with u|u <;>
    rcases binary (lineChip T x) with t|t <;>
    rcases binary (lineChip T y) with r|r <;>
    simp [u,t,r,v,p,Ne.symm p,show (1:F)+1 = 0 by decide] at e ⊢

def test {T : X.TorsionCoeff 2} (n : T ≠ 0) : X.TorsionCoeff 2 →+ F :=
  AddMonoidHom.mk' (lineChip T) (chip_add n)

theorem test_eval {T : X.TorsionCoeff 2} (n : T ≠ 0) (x : X.TorsionCoeff 2) :
    test n x = lineChip T x := rfl

theorem test_ker {T : X.TorsionCoeff 2} (n : T ≠ 0) (x : X.TorsionCoeff 2) :
    test n x = 0 ↔ x = 0 ∨ x = T := by simp [test_eval,lineChip];tauto

theorem test_ne {T : X.TorsionCoeff 2} (n : T ≠ 0) {x : X.TorsionCoeff 2} (e : x ≠ 0)
    (q : x ≠ T) : test n x = 1 := by simp [test_eval,lineChip,e,q]

theorem test_preserved {Y : WeierstrassCurve K} [Y.IsElliptic]
    (m : Mark X Y) {T : X.TorsionCoeff 2} {S : Y.TorsionCoeff 2}
    (p : T ≠ 0) (q : S ≠ 0) (e : m.two T = S) (x : X.TorsionCoeff 2) :
    test q (m.two x) = test p x := by
  rw [test_eval,test_eval,← e]
  exact chip_inj m.two.toAddMonoidHom m.injective _ _

end Mixed
end
end CasselsRelations.Arith
