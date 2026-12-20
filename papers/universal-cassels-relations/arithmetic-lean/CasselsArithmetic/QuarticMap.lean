module

public import CasselsArithmetic.QuarticWeight

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quartic
variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {E : WeierstrassCurve F}
  (a : E.a₁ = 0) (b : E.a₃ = 0)
local notation "Pt" => E.toAffine.Point
local notation "NS" => E.toAffine.Nonsingular
set_option maxHeartbeats 1500000

variable {L : Type} [Field L] [DecidableEq L] {Y : WeierstrassCurve L}
    (σ : F →+* L) (π : E.toAffine.Point →+ Y.toAffine.Point)
    (ev : ∀ x y h, ∃ k, π (.some x y h) = .some (σ x) (σ y) k)

include ev
omit [CharZero F] in
theorem abscissa_map (U : Pt) : abscissa Y (π U) = σ (abscissa E U) := by
  rcases U with _|⟨x,y,h⟩
  · rw [← Point.zero_def,map_zero]
    exact (map_zero _).symm
  · obtain ⟨p,f⟩ := ev x y h
    rw [f]; rfl

omit [CharZero F] in
theorem transfer (e₂ : Y.a₂ = σ E.a₂) (e₄ : Y.a₄ = σ E.a₄)
    (U P : Pt) : weight Y (π U) (π P) = σ (weight E U P) := by
  rcases U with _|⟨r,s,h⟩
  · rw [← Point.zero_def,map_zero,trivial,trivial,map_one]
  rcases P with _|⟨x,y,g⟩
  · rw [← Point.zero_def,map_zero,origin,origin,map_one]
  obtain ⟨k,f⟩ := ev r s h
  obtain ⟨m,l⟩ := ev x y g
  have ea := abscissa_map σ π ev (.some r s h + .some r s h)
  rw [map_add,f] at ea
  rw [f,l,weight,weight,ea]
  simp only [apply_ite σ, XWeight.den, XWeight.slopeD,e₂,e₄,plus,map_pow,map_mul,map_sub,
    map_add,map_div₀,map_ofNat,← map_neg,σ.injective.eq_iff,map_eq_zero_iff σ σ.injective]

end Quartic
end
end CasselsRelations.Arith
