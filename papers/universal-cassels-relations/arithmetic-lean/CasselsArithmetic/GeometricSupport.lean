module

public import CasselsArithmetic.GeometricBridge
public import CasselsArithmetic.GeometricPole
public import CasselsArithmetic.GeometricInteger

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti
namespace Geometric
variable {p d : ℕ} [hp : Fact p.Prime] {r : Row}
set_option maxHeartbeats 345000

open ValuativeRel
variable {D E : ℕ} {s : Row}
theorem integral_iff (cr : Certified r d) (ds : 0 < D) (h : 5 < p)
    [(target r D).IsElliptic] :
    IsLocalization.IsInteger 𝒪[ℚ_[p]] (((target r D)⁄ℚ_[p]).j) ↔ p ∉ r.bad := by
  have e := congrArg (algebraMap ℚ ℚ_[p]) (ratio r D (good_certified cr ds))
  rw [map_mul,map_intCast,map_intCast,← map_j] at e
  constructor
  · exact fun a v => pole e ((divides r h).mpr v) (prime_to cr v) a
  · exact fun a => regular e (mt (divides r h).mp a)

local notation "Q" => AlgebraicClosure ℚ

/-- Integrality at p > 5 recovers exactly the complement of the
support of WN, independently of the positive twisting parameter. -/
theorem support {e : ℕ} (cr : Certified r d) (cs : Certified s e)
    (ds : 0 < D) (es : 0 < E)
    (φ : Isogeny ((target r D)⁄Q).toAffine ((target s E)⁄Q).toAffine) :
    r.bad = s.bad := by
  let _ := (good_certified cr ds).elliptic.2
  let _ := (good_certified cs es).elliptic.2
  ext q
  have f (pr : q.Prime) (h : 5 < q) : q ∈ r.bad ↔ q ∈ s.bad := by
    let _ : Fact q.Prime := ⟨pr⟩
    apply not_iff_not.mp
    rw [← integral_iff cr ds h,← integral_iff cs es h]
    exact necessary ℚ_[q] _ _ φ
  by_cases h : q.Prime
  · let _ : Fact q.Prime := ⟨h⟩
    exact ⟨fun v => (f h (valid cr v).1).mp v,fun v => (f h (valid cs v).1).mpr v⟩
  · exact ⟨fun v => (h v.1).elim,fun v => (h v.1).elim⟩

end Geometric
end
end CasselsRelations.Arith
