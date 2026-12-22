import RMDecay
import MSData

/-! A tail bound at the rank threshold in Section 8, relative to the
whole interval. It applies even if the retained rows are very sparse. -/
open Finset Real FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid FourSelmer.Chart
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag.Window
variable {n h p Y : ℕ} {m : List ℕ}
  {ν : Bool} {l k : ℤ} {P Q : Finset ℕ}

lemma linear_decay (hh : 65536 ≤ h) :
    (2:ℝ)^(h/20) * kernelScale h (2*h) ≤ exp (-(h:ℝ)/128) := by
  have hs := (scale_le hh).1
  have a : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have b : (31:ℝ)/32 ≤ exp (-1/32) := by linarith [add_one_le_exp ((-1:ℝ)/32)]
  have r : 20*((h/20:ℕ):ℝ) ≤ h := by exact_mod_cast (show 20*(h/20) ≤ h by omega)
  unfold kernelScale
  calc
    _ ≤ exp 1 ^(h/20) * (exp 1 ^h.sqrt * exp (-1/32)^(2*h)) := by gcongr
    _ ≤ _ := by
      rw [←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) h]

lemma low_card (P : Finset ℕ) (f : ℕ → ℕ) (h : ℕ) :
    ((P.filter (fun p => 20*f p < h)).card:ℝ) ≤
      (2:ℝ)^(h/20) * ∑ p ∈ P, (2:ℝ)⁻¹^(f p) := by
  rw [←mul_one (((P.filter _).card):ℝ),←nsmul_eq_mul,←sum_const,mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by positivity))
  intro p hp
  have u := (mem_filter.mp hp).2
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def low (P : Finset ℕ) (l k : ℤ) (h : ℕ) (D : Data (n+1)) (m : List ℕ) : Finset ℕ :=
  (good P l k h m).filter (fun p => 20*(D m p).rank < h)

/-- For each tuple individually, not averaged over tuples. -/
theorem rank_tail (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples (n+1) Q) (big : ∀ q ∈ Q, 34 ≤ q)
    (hP : P ⊆ range Y) (pos : ∀ p ∈ P, 0 < width l k p)
    (D : Data (n+1)) (rule : HonestRows P Q h ν l k D)
    (hh : 65536 ≤ h) (card : n+1 = 2*h) :
    ((low P l k h D m).card:ℝ) ≤ exp (-(h:ℝ)/128) * (Y + (twist m:ℝ)) := by
  have M : (∑ p ∈ good P l k h m, (2:ℝ)⁻¹^(D m p).rank) ≤
      kernelScale h (n+1) * (Y + (twist m:ℝ)) := by
    classical
    have hs : good P l k h m ⊆ P := filter_subset _ _
    rw [kernelScale,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (actual_allowance ν z.pool old hm big (hs.trans hP) (wants (constants ν k m))) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have e := rule m p ⟨hm,hs hp,(mem_filter.mp hp).2⟩
    exact single z old hm hp (pos p (hs hp)) e.aligned e.mixed
  refine (low_card (good P l k h m) (fun p => (D m p).rank) h).trans ?_
  refine (mul_le_mul_of_nonneg_left M (by positivity)).trans ?_
  rw [←mul_assoc,card]
  exact mul_le_mul_of_nonneg_right (linear_decay hh) (by positivity)

#print axioms rank_tail
end FourSelmer.Diag.Window
