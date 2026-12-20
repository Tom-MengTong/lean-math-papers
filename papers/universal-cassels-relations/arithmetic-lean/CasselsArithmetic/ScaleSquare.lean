module

public import CasselsArithmetic.ScaleTest
public import CasselsArithmetic.ScaleInject

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

omit [(E r D).IsElliptic] [(E r B).IsElliptic] in
include k in
theorem distinct {L : Type} [Field L] [CharZero L] {u : L} (hu : u^2 = 5) :
    sourceX r B u ≠ sourceX r B (-u) := by
  intro e
  unfold sourceX at e
  have m : 4*u*(r.N:L)*B = 0 := by linear_combination e
  have ng : u ≠ 0 := by intro q;rw [q] at hu;norm_num at hu
  have nn : (r.N:L) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp k.n
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ng) nn)
    (by exact_mod_cast k.d.ne')) m

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1900000 in
/-- The two root tests detect equality after restriction to the
splitting field. Restriction is injective even at nonsplit places. -/
theorem scaled_kummer {m : ℕ} (e : B = D*m) (pos : 0 < m)
    {t : K} (s : (m:K) = t*t) {x y : K} (H : ((E r D)⁄K).toAffine.Nonsingular x y) :
    carry h k hg τ (ordMap (E r D) K (.some _ _ H)) =
      ordMap (E r B) K (.some _ _ (scaled_point e s H)) := by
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
  have hn := (neg_sq u).trans hu
  apply ordinary_res_inj k hg τ ι
  exact separate_tests (tower_root K r B hu) (tower_y K r B _)
    (tower_root K r B hn) (tower_y K r B _) (distinct k hu) _ _
    (test_scaled h k hg ι τ e pos s H hu hg tu)
    (test_scaled h k hg ι τ e pos s H hn (opposite_label hg) (by rw [map_neg,map_neg,map_neg,tu]))

theorem at_square {m : ℕ} (e : B = D*m) (pos : 0 < m) (sq : IsSquare (m:K)) :
    Preserves h k hg τ := by
  obtain ⟨t,s⟩ := sq
  rintro _ ⟨P,rfl⟩
  cases P with
  | zero => rw [← Point.zero_def,map_zero,map_zero];exact AddSubgroup.zero_mem _
  | some x y H => exact ⟨_,(scaled_kummer h k hg τ e pos s H).symm⟩

end Signed
end
end CasselsRelations.Arith
