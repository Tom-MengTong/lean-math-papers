import PrimeGaps07998.BandTotal

/-! Restore both spectral signs, both endpoint errors and the full divisor multiplicity. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Strips Fejer Ratios Finset

open scoped ComplexConjugate

def coeffCost (C : ℝ) := 1000000000*(1+C)+9600000*SmallDiv.C (α/4)
def flatCost (C L : ℝ) := coeffCost C * L^2 * p L (1-α/2)
theorem alpha4 : 0 < α/4 := by norm_num [α]
theorem coeff_pos {C : ℝ} (hc : 0 < C) : 0 < coeffCost C := by
  have := SmallDiv.C_pos alpha4
  unfold coeffCost;positivity
theorem flat_nn {C : ℝ} (hc : 0 < C) (L : ℝ) : 0 ≤ flatCost C L :=
  mul_nonneg (mul_nonneg (coeff_pos hc).le (sq_nonneg L)) (pos _ _).le

variable {L d s Y Z c C D : ℝ} {r u : ℤ} {a b : ℕ} {W : ℤ → ℂ}

theorem flat_price (hl : 1 ≤ L) (_hc : 0 < C) (hd : 0 ≤ D) :
    5*L*(2*D*bandCost C L) +
      1*D*(SmallDiv.C (α/4)*exp (α/4*(2*L))) *
        (4800000*L*exp ((1-α)*L)+4800000*L*exp ((1-α)*L)) ≤ D*flatCost C L := by
  have hp := SmallDiv.C_pos alpha4
  have h₀ := zero_le_one.trans hl
  have he : exp (α/4*(2*L))*exp ((1-α)*L) = p L (1-α/2) := by
    rw [← exp_add,p];congr 1;ring
  have hh := mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith)
    (show 0 ≤ 9600000*D*SmallDiv.C (α/4)*p L (1-α/2) by have := pos L (1-α/2);positivity)
  unfold flatCost bandCost coeffCost
  rw [← he] at hh ⊢
  linarith only [hh]

theorem plain_floor (h : Ends L Y Z) (h₀ : Basic L c) (hc : Law c C)
    (hg : Grouping.Range d s) (g : Plain L d s a b) (hr : Row (p L s) r u)
    (hd : 0 ≤ D) (hw : ∀ q ∈ Icc r u, ‖W q‖ ≤ D) :
    ‖floors Y Z W (fun _ => 1) r u (Icc a b)‖ ≤ D*flatCost C L := by
  have hl := h₀.big
  have hl' := zero_le_one.trans hl
  let P := p L (1+d)
  have hp : 1 ≤ P := pone hl' (by linarith [hg.dlo])
  have hu : P ≤ exp ((5/4)*L) := pmono hl' (by linarith [hg.dhi])
  have hw' : exp ((1-α)*L) ≤ P := pmono hl' (by unfold α;linarith [hg.dlo])
  have hb : 0.98 ≤ 1-α := by norm_num [α]
  let J := ⌊P/exp ((1-α)*L)⌋₊
  have hj := (cut_bounds (exp_pos _) hw').1
  have hJ : (J:ℝ) ≤ p L (d+α) := by
    refine (cut_bounds (exp_pos _) hw').2.2.trans_eq ?_
    change p L (1+d)/p L (1-α) = _
    rw [pdiv]
    congr 1;ring
  have ht := add_le_add (endpoint_price hl hp hu hb hw' h.low (h.order.trans h.high))
    (endpoint_price hl hp hu hb hw' (h.low.trans h.order) h.high)
  have hm := SmallDiv.C_pos alpha4
  have hz : 0 < Y := lt_of_lt_of_le (by positivity) h.low
  have he := signal_charge h h₀ hc hg g hr hd hw hj hJ
  have hn := signal_charge h h₀ hc hg g hr hd (W:=fun q => conj (W q))
    (fun q hq => by simpa only [RCLike.norm_conj] using hw q hq) hj hJ
  refine (floor_estimate hp hz (hz.trans_le h.order) hj (g.span hr)
    (span_charge h.large hp hu alpha4) zero_le_one hd (by simp) hw he ?_).trans ?_
  · simpa only [map_one] using hn
  · exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht (by positivity))).trans
      (flat_price hl hc.pos hd)

end PrimeGaps.Free
