import PrimeGaps07998.Chord

/-! Composite bound retaining a single term at the identified endpoints. -/
noncomputable section
namespace PrimeGaps.Quad
open Finset MeasureTheory

def sample (f : ℝ → ℝ) (G : ℕ) :=
  (∑ i ∈ range G, |f (i/(G:ℝ))|) / G

theorem integral_sample {f : ℝ → ℝ} {M : ℝ} (hc : Continuous f)
    (hp : Function.Periodic f 1) (h : Lifted f M) {G : ℕ} (hG : 0 < G) :
    (∫ x in (0:ℝ)..1, |f x|) ≤ sample f G + M/(12*G^2) := by
  let u := fun i : ℕ => (i:ℝ)/G
  let v := fun i : ℕ => |f (u i)|
  have hg : 0 < (G:ℝ) := by exact_mod_cast hG
  have step : ∀ i : ℕ, u (i+1)-u i = 1/G := by
    intro i
    unfold u
    push_cast
    ring
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := u) (n := G)
    (μ := volume) (fun i _ => hc.abs.intervalIntegrable (u i) (u (i+1)))
  have h0 : u 0 = 0 := by simp [u]
  have hN : u G = 1 := div_self hg.ne'
  rw [h0,hN] at hs
  have ht : ∑ i ∈ range G, v (i+1) = ∑ i ∈ range G, v i := by
    have hv : v 0 = v G := by
      unfold v
      rw [h0,hN,show f 1 = f 0 by simpa using hp 0]
    apply add_right_cancel (b := v 0)
    conv_rhs => rw [hv,← sum_range_succ]
    rw [sum_range_succ']
  rw [← hs]
  have hb : ∀ i : ℕ, (∫ x in u i..u (i+1), |f x|) ≤
      (1/G:ℝ) * (v i+v (i+1))/2 + M*(1/G:ℝ)^3/12 := by
    intro i
    have hlt : u i < u (i+1) := sub_pos.mp ((step i).symm ▸ (by positivity : 0 < (1:ℝ)/G))
    have hi := cell hc h hlt
    rw [step] at hi
    exact hi
  refine (sum_le_sum (s := range G) (fun i _ => hb i)).trans ?_
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_add_distrib,ht,sum_const,card_range,nsmul_eq_mul]
  change _ ≤ (∑ i ∈ range G, v i)/G + _
  apply le_of_eq
  field_simp
  ring

end PrimeGaps.Quad
