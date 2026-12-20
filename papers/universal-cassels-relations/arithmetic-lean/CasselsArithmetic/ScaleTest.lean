module

public import CasselsArithmetic.ScalePoint

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (ι : SeparableClosure K →ₐ[K] SeparableClosure L)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

omit [(E r B).IsElliptic] in
theorem at_root {u : L} (hu : u^2 = 5) {x y : K}
    (H : ((E r D)⁄K).toAffine.Nonsingular x y) :
    ∃ v : Lˣ, (v:L) = desc r D (sourceX r D u) (algebraMap K L x) ∧
      towerRead ι r D hu (ordMap (E r D) K (.some _ _ H)) = value v := by
  unfold towerRead extensionTest ordMap
  rw [AddMonoidHom.comp_apply,((E r D)⁄K).torsionRes_kummerMap ι,Affine.pointMap_some,
    tests,explicitCoeff1_twoTorsionCharacter_kummerMap]
  refine ⟨_,?_,rfl⟩
  by_cases f : algebraMap K L x = sourceX r D u
  · rw [coe_twoDescentUnit_some_of_eq _ _ _ _ f,evalEval_polynomialX,desc,ite_eq_left f]
    change -(algebraMap K L (algebraMap ℚ K 0) * 0 -
      (3 * sourceX r D u ^ 2 + 2 * algebraMap K L (coeffA r D:K) * sourceX r D u +
        algebraMap K L (coeffB r D:K))) = _
    rw [mul_zero,zero_sub,neg_neg,map_ratCast,map_ratCast]
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _ f,desc,ite_eq_right f]

include h k in
theorem test_scaled {m : ℕ} (e : B = D*m) (pos : 0 < m) {t : K} (s : (m:K) = t*t)
    {x y : K} (H : ((E r D)⁄K).toAffine.Nonsingular x y)
    {u : L} (hu : u^2 = 5) {j : Closure} (hj : j^2 = 5)
    (tag : ι (τ j) = algebraMap L (SeparableClosure L) u) :
    towerRead ι r B hu (carry h k hg τ (ordMap (E r D) K (.some _ _ H))) =
    towerRead ι r B hu (ordMap (E r B) K (.some _ _ (scaled_point e s H))) := by
  rw [tower_carry h k hg τ ι hu hj tag]
  obtain ⟨v,q,a⟩ := at_root ι hu H
  obtain ⟨w,b,l⟩ := at_root ι hu (scaled_point (B := B) e s H)
  rw [a,l,value_eq_square,q,b,root_scale e,map_mul,map_natCast,mul_comm]
  apply desc_scale e pos
  simpa using (show IsSquare (m:K) from ⟨_,s⟩).map (algebraMap K L)

end Signed
end
end CasselsRelations.Arith
