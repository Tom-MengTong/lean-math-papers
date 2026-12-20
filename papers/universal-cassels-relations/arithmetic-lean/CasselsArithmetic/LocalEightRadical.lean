module

public import CasselsArithmetic.LocalEightBase

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LocalEight
open Primes CasselsRelations.Frame Delta
local notation "G" => AbsoluteGaloisGroup ℚ

theorem roots {u v : Closure} {a b : ℚ} [(model a b).IsElliptic] (h : HalfData a b u v)
    {σ : G} (f : σ • h.lift4 = h.lift4) (r : σ (u^2) = u^2) :
    σ u = u ∧ σ v = v := by
  have w := congrArg Subtype.val f
  rw [coe_smul_torsionCoeff] at w
  simp only [HalfData.lift4,HalfData.liftPoint,smul_pointCoeffEquiv,Point.map_some,
    (model a b).pointCoeffEquiv.injective.eq_iff,Point.some.injEq] at w
  have k : σ v = v := by
    have p := w.2
    rw [mul_comm u v,mul_assoc,map_mul,w.1] at p
    exact mul_right_cancel₀ (mul_ne_zero h.un h.plus) p
  have a : σ (u*(u+v)) = u*(u+v) := w.1
  rw [mul_add,← sq,map_add,r, map_mul,k] at a
  exact ⟨mul_right_cancel₀ h.vn (add_left_cancel a),k⟩

theorem signs {D : ℕ} {u v z : Closure} {σ : G}
    (f : u^2 = D * v^2) (q : z^2 = D) (a : σ v = v) (b : σ z = -z) : σ u = -u := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u^2 = (z*v)^2 by rw [mul_pow,q,f]) with h|h <;>
    simp [h,a,b]

theorem good_fixed {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) [W.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation ℚ_[p]).integer (W⁄ℚ_[p])]
    [(integralModel (ValuativeRel.valuation ℚ_[p]).integer (W⁄ℚ_[p])).IsElliptic]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    (odd : ¬ p ∣ 2) {s : AbsoluteGaloisGroup ℚ_[p]} (t : s ∈ inert ℚ_[p])
    (x : W.TorsionCoeff 4) : absoluteGaloisGroupMap τ s • x = x := by
  have n : ¬ p ∣ 4 := by
    change ¬ p ∣ 2 * 2
    exact fun d => ((Fact.out : Nat.Prime p).dvd_mul.mp d).elim odd odd
  apply (atFour τ W).injective
  change W.torsionCoeffBaseChange τ 4 _ = W.torsionCoeffBaseChange τ 4 _
  refine (W.torsionCoeffBaseChange_smul τ 4 s x).trans ?_
  apply Subtype.ext
  rw [coe_smul_torsionCoeff]
  have k : (4:ℕ) • (W.torsionCoeffBaseChange τ 4 x).val =
      (W⁄ℚ_[p]).basePointCoeff 0 := by
    rw [map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (W.torsionCoeffBaseChange τ 4 x).property
  obtain ⟨σ,b,rfl⟩ := t
  exact smul_pointCoeff_eq_self_of_mem_inertiaSubgroup (padic_residue_ne_zero n) k b

end LocalEight
end
end CasselsRelations.Arith
