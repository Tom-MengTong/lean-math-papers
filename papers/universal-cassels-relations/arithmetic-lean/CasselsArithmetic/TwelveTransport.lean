module

public import CasselsArithmetic.TwelveRead

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
local notation "Z" => ℤ_[2]
local notation "R" => ℚ_[2]

variable {r s : Row} {D d : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]

theorem read_carry_twelve {L : Type} [Field L] [CharZero L] [Algebra R L] [DecidableEq L]
    (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure R)
    (c : Certified r d) (b : Certified s d) (m : D ≡ 13 [MOD 40])
    {y z : R} (P : ((Xcurve r D)⁄R).toAffine.Nonsingular 12 y)
    (Q : ((Xcurve s D)⁄R).toAffine.Nonsingular 12 z)
    (ι : SeparableClosure R →ₐ[R] SeparableClosure L)
    (j : L) (hj : j^2 = 5) (i : Closure) (hi : i^2 = 5)
    (tag : ι (τ i) = algebraMap L (SeparableClosure L) j) :
    towerRead ι s D hj (carry h k hg τ (ordMap (Xcurve r D) R (.some 12 y P))) =
      towerRead ι s D hj (ordMap (Xcurve s D) R (.some 12 z Q)) := by
  rw [tower_carry ι h k hg τ hj hi tag]
  obtain ⟨v,l,x⟩ := twelve_read ι c m hj P
  obtain ⟨w,f,t⟩ := twelve_read ι b m hj Q
  rw [x,t,value_eq_square,l,f]
  exact twelve_square c b m hj

set_option maxHeartbeats 900000 in
theorem carry_twelve (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure R)
    (c : Certified r d) (b : Certified s d) (m : D ≡ 13 [MOD 40])
    {y z : R} (P : ((Xcurve r D)⁄R).toAffine.Nonsingular 12 y)
    (Q : ((Xcurve s D)⁄R).toAffine.Nonsingular 12 z) :
    carry h k hg τ (ordMap (Xcurve r D) R (.some 12 y P)) =
      ordMap (Xcurve s D) R (.some 12 z Q) := by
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
  have cmp := read_carry_twelve h k hg τ c b m P Q ι
  have ne : targetX s D u ≠ targetX s D (-u) := by
    have diff : targetX s D u - targetX s D (-u) = 4*u*(D:S)*(s.W:S)^2 := by
      unfold targetX;ring
    have nd : (D:S) ≠ 0 := by exact_mod_cast k.d.ne'
    have w : (s.W:S) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp k.w
    have gu : u ≠ 0 := by intro t;rw [t] at hu;norm_num at hu
    exact sub_ne_zero.mp (by rw [diff];exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) gu) nd) (pow_ne_zero _ w))
  have hn := (neg_sq u).trans hu
  apply ordinary_res_inj k hg τ ι
  exact separate_tests (tower_root R s D hu) (tower_y R s D _)
    (tower_root R s D hn) (tower_y R s D _) ne _ _ (cmp u hu g hg tu)
    (cmp (-u) hn (-g) ((neg_sq g).trans hg) (by rw [map_neg,map_neg,map_neg,tu]))

end
end CasselsRelations.Arith
