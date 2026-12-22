import RMFrame
/-! The actual mixed matrix on every retained row, averaged over p.
This estimate uses only the mixed tangent formula. -/
open Finset FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid FourSelmer.Chart
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag
variable {n h p Y : ℕ} {d : Frame (n+1)} {m : List ℕ}
  {ν : Bool} {l k : ℤ} {P Q : Finset ℕ} {V : Places}

lemma single (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples (n+1) Q) (hp : p ∈ good P l k h m)
    (pos : 0 < width l k p)
    (a : Aligned (width l k p) p (affineValue l k p) m d) (b : MixedRule ν l k p m d) :
    (2:ℝ)⁻¹^d.rank ≤ (2:ℝ)^h.sqrt *
      allowance (panel ν l k m) (wants (constants ν k m)) m.toFinset p := by
  classical
  obtain ⟨hp',hr⟩ := mem_filter.mp hp
  have hm' := presentation z old hm hp' a b
  refine hm'.loss_bound.trans (mul_le_mul_of_nonneg_right ?_ (allowance_nn _ _ _ _))
  apply pow_le_pow_right₀ (by norm_num)
  refine card_image_le.trans ?_
  unfold width
  rw [piv_size (z.free _ hp') rfl (card_pos.mp pos) hr.2.1]
  exact (Nat.sub_le _ _).trans (Nat.le_sqrt'.mpr hr.2.2)

def kernelScale (h n : ℕ) := (2:ℝ)^h.sqrt * (31/32:ℝ)^n

theorem mean (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples (n+1) Q) (big : ∀ q ∈ Q, 34 ≤ q)
    (hP : P ⊆ range Y) (pos : ∀ p ∈ P, 0 < width l k p)
    (f : Marks V ν l k (n+1) h P Q)
    (rule : ∀ p e, MixedRule ν l k p m (f m p e).frame) :
    (∑ p ∈ good P l k h m, (2:ℝ)⁻¹^(matrix f m p).rank) ≤
      kernelScale h (n+1) * (Y + (twist m:ℝ)) := by
  classical
  have hs : good P l k h m ⊆ P := filter_subset _ _
  rw [kernelScale,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (actual_allowance ν z.pool old hm big (hs.trans hP) (wants (constants ν k m))) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have e : Input P Q (n+1) h l k m p := ⟨hm,hs hp,(mem_filter.mp hp).2⟩
  rw [matrix_eq f e]
  exact single z old hm hp (pos p (hs hp)) (f m p e).aligned (rule p e)

#print axioms single
#print axioms mean
end FourSelmer.Diag
