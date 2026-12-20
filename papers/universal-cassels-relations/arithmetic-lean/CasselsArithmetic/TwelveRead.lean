module

public import CasselsArithmetic.TowerLabels
public import CasselsArithmetic.TwelveSquare
public import CasselsArithmetic.Twelve

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
local notation "Z" => ℤ_[2]
local notation "R" => ℚ_[2]
variable {r s : Row} {D d : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    {L : Type} [Field L] [CharZero L] [Algebra R L] [DecidableEq L]
    (ι : SeparableClosure R →ₐ[R] SeparableClosure L)

omit [(Xcurve s D).IsElliptic] in
theorem has_twelve (c : Certified r d) (e : D ≡ 13 [MOD 40]) :
    ∃ y : R, ((Xcurve r D)⁄R).toAffine.Nonsingular 12 y := by
  obtain ⟨a,b⟩ := mod8_data c e
  let m : ℤ := 3*(9-3*(halfA r*D)+5*(r.N.natAbs*D:ℤ)^2)
  have odd : m ≡ 1 [ZMOD 8] := by
    unfold m
    unfold Int.ModEq at *
    omega
  have sq : IsSquare ((12:R)*(12^2+((-2*coeffA r D:ℚ):R)*12+(coeffT r D:R))) := by
    convert (cancel_square (m:R) (show (8:R) ≠ 0 by norm_num)).mpr (square_eight odd) using 1
    unfold coeffA coeffT m
    rw [twice_half]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_sub,Int.cast_natCast,
      Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_intCast,
      Int.cast_ofNat,Rat.cast_pow]
    ring
  obtain ⟨y,t⟩ := sq
  refine ⟨y,equation_iff_nonsingular.mp ?_⟩
  rw [equation_iff]
  change y^2 + algebraMap ℚ R 0*12*y + algebraMap ℚ R 0*y =
    12^3 + ((-2*coeffA r D:ℚ):R)*12^2 + (coeffT r D:R)*12 + algebraMap ℚ R 0
  rw [map_zero]
  linear_combination -t

omit [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic] [Algebra R L] [DecidableEq L] in
theorem twelve_ne (c : Certified r d) (m : D ≡ 13 [MOD 40]) {u : L} (hu : u^2 = 5) :
    12 ≠ targetX r D u := by
  obtain ⟨A,B,a,b,t⟩ := twelve_coeff (L := L) c m
  have n : A*A-A*B-B*B ≡ 3 [ZMOD 8] := (((a.mul a).sub (a.mul b)).sub (b.mul b)).trans (by decide)
  intro h
  have e : (A:L)-B*((1+u)/2) = 0 := (mul_eq_zero.mp ((t u).symm.trans (sub_eq_zero.mpr h))).resolve_left (by norm_num)
  have q : ((1+u)/2)^2 = (1+u)/2+1 := by linear_combination hu/4
  have eq : (A:L)*A-A*B-B*B = 0 := by
    linear_combination ((A:L)-B+B*((1+u)/2))*e + (B:L)^2*q
  have eq' : A*A-A*B-B*B = 0 := by exact_mod_cast eq
  rw [eq'] at n
  revert n
  decide

omit [(Xcurve s D).IsElliptic] in
theorem twelve_read (c : Certified r d) (m : D ≡ 13 [MOD 40]) {u : L} (hu : u^2 = 5)
    {y : R} (p : ((Xcurve r D)⁄R).toAffine.Nonsingular 12 y) :
    ∃ v : Lˣ, (v:L) = 12 - targetX r D u ∧
      towerRead ι r D hu (ordMap (Xcurve r D) R (.some 12 y p)) = value v := by
  have ne : algebraMap R L 12 ≠ targetX r D u := by rw [map_ofNat]; exact twelve_ne c m hu
  unfold towerRead extensionTest ordMap
  rw [AddMonoidHom.comp_apply,((Xcurve r D)⁄R).torsionRes_kummerMap ι,Affine.pointMap_some,
    tests,explicitCoeff1_twoTorsionCharacter_kummerMap]
  refine ⟨_,?_,rfl⟩
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _ ne,map_ofNat]

end
end CasselsRelations.Arith
