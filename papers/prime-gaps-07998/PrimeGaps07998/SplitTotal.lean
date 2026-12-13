import PrimeGaps07998.SplitLabels

/-! The balanced branch on the original tagged rectangle, with the exact sharp interval for the selected subproduct. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {L c C y z x r : ℝ} {A : Sets ι} {I : Finset ι} {f : Weights ι}

theorem split_total (h : Ample L c C) (e : Fejer.Ends L y z) (g : SplitScale x r)
    (hd : Fintype.card ι ≤ 16) (ha : Positive A) (hf : Small L A f)
    (ha' : ∀ u ∈ grid A I, prodAt I u ∈ domain L x)
    (hb' : ∀ v ∈ grid A Iᶜ, prodAt Iᶜ v ∈ domain L r)
    (G : Finset ι) (N T : ℕ) : |total A G f N T y z| ≤ boxPrice L := by
  have hh := on_labels h e g hd ha ha' hb'
  have hu := h.grid_bits hd ha (fun u hu => domain_cap h g.xu (ha' u hu))
  have he := gate_bound hh hu (prodAt G) (prodAt G) (fun _ hv => ha.prod_grid hv G) N T
  have hb := bp L
  have hp := gp L
  have hm := scaled_pair he (pow_pos hb 16) (pow_pos hb 16)
    (u:=wtAt I f) (v:=wtAt Iᶜ f) (fun _ hv => hf.wt h hd hv) (fun _ hv => hf.wt h hd hv)
  rw [divided A G I]
  unfold Masks.pair at hm
  simp only [mul_assoc] at hm ⊢
  refine hm.trans ?_
  have hv : (bits L:ℝ)+(bits L:ℝ) ≤ B L^3 := by
    rw [← two_mul,pow_succ']
    exact mul_le_mul (by linarith [h.big]) h.bits_le (by positivity) hb.le
  have ht := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ B L^70*goal L)
  have hk := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (show 73 ≤ 100 by decide)) hp.le
  unfold boxPrice
  linarith only [ht,hk]

end PrimeGaps.HB
