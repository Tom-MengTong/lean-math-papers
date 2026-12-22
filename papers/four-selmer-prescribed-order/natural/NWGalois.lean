import NWSign
import NWFixed

open TauCeti WeierstrassCurve
open scoped Classical
noncomputable section
namespace FourSelmer.Twist
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
  {d : K} {u : (SeparableClosure K)ˣ}

lemma zero_lift (hu : (u:SeparableClosure K)^2 = algebraMap K _ d)
    (x : W.PointCoeff) (n : ℕ) : n • lift W hu x = 0 ↔ n • x = 0 := by
  rw [←map_nsmul,map_eq_zero_iff _ (lift W hu).injective]

lemma pm_lift (hu : (u:SeparableClosure K)^2 = algebraMap K _ d)
    (x : W.PointCoeff) (σ : AbsoluteGaloisGroup K) :
    (σ • lift W hu x = lift W hu x ∨ σ • lift W hu x = -lift W hu x) ↔
      (σ • x = x ∨ σ • x = -x) := by
  rw [conjugate]
  split
  · rw [←map_neg,(lift W hu).injective.eq_iff,(lift W hu).injective.eq_iff]
  · rw [neg_inj,neg_eq_iff_eq_neg,←map_neg,(lift W hu).injective.eq_iff,
      (lift W hu).injective.eq_iff,or_comm]

theorem noLine_model (hd : d ≠ 0) : NoLine (model W d) ↔ NoLine W := by
  obtain ⟨u,hu⟩ := unit_root hd
  simp only [NoLine,(lift W hu).surjective.forall,zero_lift,pm_lift]

theorem split_model (hd : d ≠ 0) : Split (model W d) ↔ Split W := by
  obtain ⟨u,hu⟩ := unit_root hd
  unfold Split
  rw [(lift W hu).surjective.forall]
  refine forall_congr' fun x => ?_
  rw [zero_lift]
  refine forall_congr' fun h => forall_congr' fun σ => ?_
  have e : -x=x := neg_eq_of_add_eq_zero_right (by rwa [←two_nsmul])
  rw [conjugate]
  split
  · exact (lift W hu).injective.eq_iff
  · rw [neg_eq_iff_eq_neg,←map_neg,e,(lift W hu).injective.eq_iff]

#print axioms noLine_model
#print axioms split_model
end FourSelmer.Twist
