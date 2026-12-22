import ZUSees
import CasselsArithmetic.MixedPlane

/-! Reading one coordinate of a translate of a half. The double need
only be fixed by the automorphism being tested. The calculation uses
the two-division identities as in the companion's MixedDivision. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Bridge
open Mixed
variable {K : Type} [Field K]
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K

variable {W : WeierstrassCurve K}
def divRoot (e : L) (P : (W⁄(SeparableClosure K)).toAffine.Point) : L :=
  ((P.xCoord-e)^2 + (W⁄(SeparableClosure K)).toAffine.polynomialX.evalEval e 0) /
    (W⁄(SeparableClosure K)).toAffine.polynomialY.evalEval P.xCoord P.yCoord

theorem divRoot_map {e : L} (g : G) (f : g e = e) (P : (W⁄(SeparableClosure K)).toAffine.Point) :
    g (divRoot e P) = divRoot e (Point.map g.toAlgHom P) := by
  simp [divRoot,evalEval_polynomialY,evalEval_polynomialX,map_ofNat,f]

set_option maxHeartbeats 700000
theorem translated {e : L} (T : (W⁄(SeparableClosure K)).toAffine.Nonsingular e 0) (a : (W⁄(SeparableClosure K)).toAffine.polynomialY.evalEval e 0 = 0)
    (g : G) (f : g e = e) (P R : (W⁄(SeparableClosure K)).toAffine.Point)
    (n : P+P ≠ 0) (w : R+R = 0) (t : Point.map g.toAlgHom P = P+R) :
    Sees (K:=K) g ((P+P).xCoord-e) (lineChip (.some _ _ T) R) := by
  refine ⟨divRoot e P,?_,?_⟩
  · cases P with
    | zero => exact (n (zero_add _)).elim
    | some x y h =>
      have j := mt (Point.some_add_self_eq_zero_iff h).mpr n
      simp only [divRoot,Point.xCoord_some,Point.yCoord_some,div_pow]
      exact (div_eq_iff (pow_ne_zero 2 j)).mpr
        (Point.xCoord_add_self_sub_mul_sq T.1 a h j).symm
  rw [divRoot_map g f,t]
  have u (J : (W⁄(SeparableClosure K)).toAffine.Point) (k : J+J ≠ 0) :
      divRoot e (J+R) = (if R = 0 ∨ R = .some _ _ T then 1 else -1)*divRoot e J := by
    cases J with
    | zero => exact (k (zero_add _)).elim
    | some x y p =>
      simp only [divRoot,Point.xCoord_some,Point.yCoord_some]
      exact Point.sq_xCoord_add_sub_add_evalEval_polynomialX_div T a p
        (mt (Point.some_add_self_eq_zero_iff p).mpr k) w
  rw [u P n]
  by_cases i : R = 0 ∨ R = .some _ _ T <;> simp [i,lineChip]

theorem read_half [CharZero K] [W.IsElliptic] {T : W.TorsionCoeff 2} (n : T ≠ 0)
    {e : L} (h : (W⁄(SeparableClosure K)).toAffine.Nonsingular e 0) (a : (W⁄(SeparableClosure K)).toAffine.polynomialY.evalEval e 0 = 0)
    (l : T.val = W.pointCoeffEquiv (.some _ _ h))
    (g : G) (f : g e = e) (P : W.PointCoeff)
    {x y : L} (H : (W⁄(SeparableClosure K)).toAffine.Nonsingular x y)
    (q : P+P = W.pointCoeffEquiv (.some _ _ H))
    (R : W.TorsionCoeff 2) (t : g • P = P + R.val) :
    Sees (K:=K) g (x-e) (test n R) := by
  let u := W.pointCoeffEquiv
  obtain ⟨p,hp⟩ := u.surjective P
  obtain ⟨r,hr⟩ := u.surjective R.val
  have t' : Point.map g.toAlgHom p = p+r := by
    apply u.injective
    rw [map_add,hp,hr,show u (Point.map g.toAlgHom p) = g • u p
      from (smul_pointCoeffEquiv _ g _).symm,hp,t]
  have pa : p+p = Point.some x y H := u.injective (by rw [map_add,hp,q])
  have rn : r+r = 0 := u.injective (by rw [map_add,hr,← AddSubgroup.coe_add,two_zero,map_zero];rfl)
  have k := translated h a g f p r (by rw [pa];exact Point.some_ne_zero _) rn t'
  rw [pa,Point.xCoord_some] at k
  have m := chip_inj u.toAddMonoidHom u.injective (.some _ _ h) r
  change lineChip (W.pointCoeffEquiv (.some _ _ h)) (u r) = _ at m
  rw [hr,← l] at m
  have b := chip_inj (AddSubgroup.torsionBy W.PointCoeff (↑(2:ℕ))).subtype
    (AddSubgroup.subtype_injective _) T R
  rw [←m,show lineChip T.val R.val = test n R from b] at k
  exact k

#print axioms read_half
end FourSelmer.Bridge
