module

public import CasselsArithmetic.TwistTests

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
local notation "R" => ℚ_[2]
variable {r : Row} {D B d : ℕ}
section
variable {L : Type} [Field L] [CharZero L] [Algebra R L]
theorem twelve_square (c : Certified r d) (m : D ≡ 13 [MOD 40])
    (m' : B ≡ 13 [MOD 40]) {u : L} (hu : u^2 = 5) :
    IsSquare ((12-targetX r D u)*(12-targetX r B u)) := by
  obtain ⟨A,B₀,a,h,t⟩ := twelve_coeff (L := L) c m
  obtain ⟨C,F,x,y,j⟩ := twelve_coeff (L := L) c m'
  rw [t,j]
  have g : ((1+u)/2)^2 = (1+u)/2+1 := by linear_combination hu/4
  convert (show IsSquare ((4:L)*4) from ⟨4,rfl⟩).mul (slope_product g a h x y) using 1
  ring
end
variable [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
theorem read_carry_twelve {L : Type} [Field L] [CharZero L] [Algebra R L] [DecidableEq L]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure R)
    (c : Certified r d) (m : D ≡ 13 [MOD 40]) (m' : B ≡ 13 [MOD 40])
    {y z : R} (P : ((Xcurve r D)⁄R).toAffine.Nonsingular 12 y)
    (Q : ((Xcurve r B)⁄R).toAffine.Nonsingular 12 z)
    (ι : SeparableClosure R →ₐ[R] SeparableClosure L)
    (j : L) (hj : j^2 = 5) (i : Closure) (hi : i^2 = 5)
    (tag : ι (τ i) = algebraMap L (SeparableClosure L) j) :
    towerRead ι r B hj (carry h k hg τ (ordMap (Xcurve r D) R (.some 12 y P))) =
      towerRead ι r B hj (ordMap (Xcurve r B) R (.some 12 z Q)) := by
  rw [tower_carry h k hg τ ι hj hi tag]
  obtain ⟨v,l,x⟩ := twelve_read ι c m hj P
  obtain ⟨w,f,t⟩ := twelve_read ι c m' hj Q
  rw [x,t,value_eq_square,l,f]
  exact twelve_square c m m' hj

set_option maxHeartbeats 900000 in
theorem carry_twelve (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure R)
    (c : Certified r d) (m : D ≡ 13 [MOD 40]) (m' : B ≡ 13 [MOD 40])
    {y z : R} (P : ((Xcurve r D)⁄R).toAffine.Nonsingular 12 y)
    (Q : ((Xcurve r B)⁄R).toAffine.Nonsingular 12 z) :
    carry h k hg τ (ordMap (Xcurve r D) R (.some 12 y P)) =
      ordMap (Xcurve r B) R (.some 12 z Q) := by
  let S := SplitField (τ g)
  let u : S := ⟨τ g,IntermediateField.subset_adjoin R _ (Set.mem_singleton _)⟩
  have hu : u^2 = 5 := by
    apply Subtype.ext
    change (τ g)^2 = 5
    rw [← map_pow,hg,map_ofNat]
  let ι := (separableClosureAlgEquiv R S S.val).toAlgHom
  have tu : ι (τ g) = algebraMap S (SeparableClosure S) u :=
    (separableClosureAlgEquiv_apply R S S.val (τ g)).trans
      (separableClosureRingEquiv_symm_apply_eq_algebraMap R S S.val u)
  have cmp := read_carry_twelve h k hg τ c m m' P Q ι
  have ne : targetX r B u ≠ targetX r B (-u) := by
    have diff : targetX r B u - targetX r B (-u) = 4*u*(B:S)*(r.W:S)^2 := by
      unfold targetX;ring
    have nd : (B:S) ≠ 0 := by exact_mod_cast k.d.ne'
    have w : (r.W:S) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp k.w
    have gu : u ≠ 0 := by intro t;rw [t] at hu;norm_num at hu
    exact sub_ne_zero.mp (by rw [diff];exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) gu) nd) (pow_ne_zero _ w))
  have hn := (neg_sq u).trans hu
  apply ordinary_res_inj k hg τ ι
  exact separate_tests (tower_root R r B hu) (tower_y R r B _)
    (tower_root R r B hn) (tower_y R r B _) ne _ _ (cmp u hu g hg tu)
    (cmp (-u) hn (-g) ((neg_sq g).trans hg) (by rw [map_neg,map_neg,map_neg,tu]))

end Twist
end
end CasselsRelations.Arith
