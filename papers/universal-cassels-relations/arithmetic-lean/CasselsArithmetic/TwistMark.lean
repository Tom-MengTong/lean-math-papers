module

public import CasselsArithmetic.TwistTests

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (ι : SeparableClosure K →ₐ[K] SeparableClosure L)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
abbrev mark (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] (K : Type) [Field K] [CharZero K]
    [DecidableEq K] := ordMap (Xcurve r D) K (localT (-2*coeffA r D) (coeffT r D) K)

omit [(Xcurve r B).IsElliptic] [DecidableEq L] [Algebra K L] [CharZero L] in
theorem first_mark :
    ∃ v : Kˣ, (v:K) = 5 ∧ readT (-2*coeffA r D) (coeffT r D) K (mark r D K) = value v :=
  project_zero (a := -2*coeffA r D) (b := coeffT r D)
    (k := 4*(r.N.natAbs:K)*D) (by unfold coeffT;push_cast;ring)

omit [(Xcurve r B).IsElliptic] in
include h in
theorem second_mark {u : L} (hu : u^2 = 5) :
    ∃ v : Lˣ, (v:L) = -targetX r D u ∧ towerRead ι r D hu (mark r D K) = value v := by
  unfold mark localT towerRead extensionTest ordMap
  rw [AddMonoidHom.comp_apply,((Xcurve r D)⁄K).torsionRes_kummerMap ι,Affine.pointMap_some,
    tests,explicitCoeff1_twoTorsionCharacter_kummerMap]
  have ne : algebraMap K L 0 ≠ targetX r D u := by rw [map_zero];exact (h.roots_ne hu).2.symm
  refine ⟨_,?_,rfl⟩
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _ ne,map_zero,zero_sub]

include h in
theorem compare_read {m : ℕ} (e : B = D*m)
    {u : L} (hu : u^2 = 5) {j : Closure} (hj : j^2 = 5)
    (tag : ι (τ j) = algebraMap L (SeparableClosure L) u) :
    towerRead ι r B hu (carry h k hg τ (mark r D K)) =
      towerRead ι r B hu (mark r B K) ↔ IsSquare (m:L) := by
  rw [tower_carry h k hg τ ι hu hj tag]
  obtain ⟨v,l,x⟩ := second_mark h ι hu
  obtain ⟨w,f,t⟩ := second_mark k ι hu
  rw [x,t,value_eq_square,l,f]
  have eq : -targetX r D u * -targetX r B u = (targetX r D u)^2 * (m:L) := by
    rw [e];unfold targetX coeffA;push_cast;ring
  rw [eq,cancel_square _ (h.roots_ne hu).2]

omit [Algebra K L] [DecidableEq L] [CharZero L] in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
theorem compare_mark {m : ℕ} (e : B = D*m) :
    carry h k hg τ (mark r D K) = mark r B K ↔ IsSquare (m:SplitField (τ g)) := by
  let S := SplitField (τ g)
  let u : S := ⟨τ g,IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have hu : u^2 = 5 := by
    apply Subtype.ext
    change (τ g)^2 = 5
    rw [← map_pow,hg,map_ofNat]
  let ι := (separableClosureAlgEquiv K S S.val).toAlgHom
  have tu : ι (τ g) = algebraMap S (SeparableClosure S) u :=
    (separableClosureAlgEquiv_apply K S S.val (τ g)).trans
      (separableClosureRingEquiv_symm_apply_eq_algebraMap K S S.val u)
  have cmp := compare_read h k hg ι τ e hu hg tu
  constructor
  · intro t
    exact cmp.mp (by rw [t])
  intro t
  have ne : targetX r B u ≠ targetX r B (-u) := by
    have diff : targetX r B u - targetX r B (-u) = 4*u*(B:S)*(r.W:S)^2 := by unfold targetX;ring
    have nd : (B:S) ≠ 0 := by exact_mod_cast k.d.ne'
    have w : (r.W:S) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp k.w
    have gu : u ≠ 0 := by intro a;rw [a] at hu;norm_num at hu
    exact sub_ne_zero.mp (by rw [diff];exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) gu) nd) (pow_ne_zero _ w))
  have hn := (neg_sq u).trans hu
  apply ordinary_res_inj k hg τ ι
  exact separate_tests (tower_root K r B hu) (tower_y K r B _)
    (tower_root K r B hn) (tower_y K r B _) ne _ _ (cmp.mpr t)
      ((compare_read h k hg ι τ e hn (opposite_label hg) (by rw [map_neg,map_neg,map_neg,tu])).mpr t)

end Twist
end
end CasselsRelations.Arith
