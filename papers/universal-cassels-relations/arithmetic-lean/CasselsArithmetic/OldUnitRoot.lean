module

public import CasselsArithmetic.OldUnitDivision

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace OldUnit
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [pp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "C" => SeparableClosure ℚ_[p]
local notation "V" => valuation (SeparableClosure ℚ_[p])
local notation "ι" => algebraMap ℚ_[p] (SeparableClosure ℚ_[p])
local notation "G" => AbsoluteGaloisGroup ℚ_[p]
variable {X : WeierstrassCurve ℚ_[p]}
open Mixed Delta

structure Root (T : X.TorsionCoeff 2) where
  e : C
  ns : (X⁄C).toAffine.Nonsingular e 0
  dy : (X⁄C).toAffine.polynomialY.evalEval e 0 = 0
  coord : T.val = X.pointCoeffEquiv (.some _ _ ns)
  fixed : ∀ s : G, s e = e

variable {T : X.TorsionCoeff 2}
theorem Root.nz (u : Root T) : T ≠ 0 := by
  intro i
  have h := u.coord
  have a : T.val = 0 := by rw [i];rfl
  exact Point.some_ne_zero u.ns (X.pointCoeffEquiv.injective (h.symm.trans (a.trans (map_zero _).symm)))

theorem Root.translate (u : Root T) (t : G) (R : (X⁄C).toAffine.Point)
    (c : Point.map t.toAlgHom R = R + Point.some _ _ u.ns) :
    R ≠ 0 ∧ (R.xCoord-u.e) * t (R.xCoord-u.e) =
      -(X⁄C).toAffine.polynomialX.evalEval u.e 0 := by
  cases R with
  | zero =>
    rw [Point.zero_def.symm,map_zero,zero_add] at c
    exact (Point.some_ne_zero _ c.symm).elim
  | some x y H =>
    have ne : x ≠ u.e := by
      intro j
      have i : y = 0 := by
        rcases Y_eq_of_X_eq H.1 u.ns.1 j with k|k
        · exact k
        have d := u.dy
        simp only [evalEval_polynomialY] at d
        rw [k,negY]
        linear_combination -d
      have a : Point.some x y H = Point.some _ _ u.ns := by subst y; subst x; rfl
      rw [a,(Point.some_add_self_eq_zero_iff u.ns).mpr u.dy] at c
      exact Point.some_ne_zero _ ((Point.map_injective t.toAlgHom) (c.trans (map_zero _).symm))
    refine ⟨Point.some_ne_zero _,?_⟩
    have l := Point.xCoord_add_sub_mul_sub u.ns u.dy H ne
    rw [← c,Point.xCoord_map] at l
    rw [mul_comm,map_sub,u.fixed,Point.xCoord_some]
    rwa [Point.xCoord_some] at l

def Root.slope (u : Root T) : C := -(X⁄C).toAffine.polynomialX.evalEval u.e 0

end OldUnit
end
end CasselsRelations.Arith
