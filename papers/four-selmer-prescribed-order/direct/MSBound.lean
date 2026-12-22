import MSData
import RMSample

/-! Control rank loss uniformly over all matrices satisfying the local
rules, without the intermediate perfect-quotient witness. -/
open Finset Filter Real FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid FourSelmer.Chart
noncomputable section
namespace FourSelmer.Diag
variable {X κ A : ℝ} {l k : ℤ} {P Q B : Finset ℕ} {h n j : ℕ} {m : List ℕ}
  {ν : Bool} {D : Data (n+1)}

theorem honest_saving (hk : 0 < κ) (hx : exp 1 ≤ X) (ha : A < X)
    (hh : 65536 ≤ height κ X)
    (z : Range X A (height κ X) j) (a : AffineSample B P l k A X)
    (d : Scope P Q l k (height κ X)) (old : Place.Old Q l k) (big : ∀ q ∈ Q, 34 ≤ q)
    (low' : ∀ p ∈ P, X ≤ A*affineValue l k p)
    (hm : m ∈ tuples (n+1) Q) (hn : n+1 = 2*height κ X)
    (L : HonestRows P Q (height κ X) ν l k D) (r : ℝ) :
    (∑ p ∈ good P l k (height κ X) m, (D m p).expense) ≤
      rankBudget κ A r / (log X)^r * P.card := by
  classical
  obtain ⟨hP,hd⟩ := extent z a d hm hn
  let Y := ⌈A*X⌉₊+1
  let h := height κ X
  let c := h/256
  have hs : good P l k h m ⊆ P := filter_subset _ _
  have he : (∑ p ∈ good P l k h m, (2:ℝ)⁻¹^(D m p).rank) ≤
      kernelScale h (n+1) * (Y + (twist m:ℝ)) := by
    rw [kernelScale,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (actual_allowance ν d.pool old hm big (hs.trans hP) (wants (constants ν k m))) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have f := L m p ⟨hm,hs hp,(mem_filter.mp hp).2⟩
    exact single d old hm hp (width_pos z.hf ha low' p (hs hp)) f.aligned f.mixed
  have ht : ((good P l k h m).card:ℝ) ≤ Y + (twist m:ℝ) := by
    apply le_add_of_le_of_nonneg _ (Nat.cast_nonneg _)
    exact_mod_cast (card_le_card (hs.trans hP)).trans (card_range Y).le
  refine le_trans ?_ (show rate h (n+1) c * (Y + (twist m:ℝ)) ≤ _ from ?_)
  · refine le_trans (sum_le_sum (fun p _ => per_frame (D m p) c)) ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,rate,add_mul,
      mul_comm ((good P l k h m).card:ℝ),mul_assoc (2*2^(2*c):ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
      (mul_le_mul_of_nonneg_left he (by positivity))
  · rw [hn]
    exact truncate hk z.hf hx hh a hd r

#print axioms honest_saving
end FourSelmer.Diag
