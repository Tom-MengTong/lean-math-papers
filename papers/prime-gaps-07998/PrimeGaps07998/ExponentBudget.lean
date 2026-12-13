import PrimeGaps07998.Routing

/-!
# The logarithmic costs in LINES

One exponent for each term before any M^{o(1)} losses. These are exact
statements about exponents. The underlying exponential-sum estimates are
not assumed as Lean axioms and are not proved in this file.
-/
noncomputable section
namespace PrimeGaps.Grouping

variable {s d k g t z f r : ℝ}

theorem split_costs (hd : d ≤ t) (hr : lower t ≤ r) (hu : r ≤ upper t) :
    1+d-r ≤ 1-α ∧ r+3/4*(1+d-r) ≤ 1-α/4 := by
  unfold lower upper at *
  constructor <;> linarith

theorem Range.common (h : Range d s) (hk : 0 ≤ k) (hK : k ≤ d+α) :
    0.79438 ≤ k + 1 - d ∧ k + 1 - d ≤ 1 + α ∧
    (1+α)/2 ≤ 1-α ∧ 3/2*(1+d)-1 ≤ 1-α ∧
    2*s+(1+d-s)-(α+s-(k+1-d))-k = 2-α ∧
    2*(1+d)-α-s ≤ 2-α ∧ 2*(1+d)-2*s ≤ 2-α := by
  obtain ⟨_,hu,hl,_,_,_⟩ := h
  unfold α at *
  refine ⟨?_,?_,?_,?_,by ring,?_,?_⟩ <;> linarith

/-- The original paired endpoint factor (F₀/M)² is essential here. -/
theorem Range.low_frequency (h : Range d s) (hf : f ≤ s+0.02) :
    f ≤ 0.85 ∧ f/2-s ≤ 0.01-0.57/2 ∧
    s+f ≤ 1.68 ∧ 2*(f-1)+2*(1+d)+f/2-s ≤ 1.83624 ∧
    2*(f-1)+2*(1+d)-f/2 ≤ 1.68624 := by
  obtain ⟨_,hu,hl,hs,_,_⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem Range.high_geometry (h : Range d s) (hf : s+0.02 < f)
    (hk : k ≤ d+α) (hz : 2*d ≤ z) :
    α + s - f ≤ α - 0.02 ∧ α - 0.02 < 0 ∧ d - α ≤ z - k ∧
    0 < d - α ∧ 1+2*d-α-s ≤ (1+d-s)+z-k ∧ 0 < 1+2*d-α-s := by
  obtain ⟨hd,_,_,hs,_,_⟩ := h
  unfold α at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem Range.stationary (h : Range d s) (hg : g ≤ α+s) (ht : (1+2*d-α-s)/2 ≤ t) :
    2*(1+d)+2*g/3-s-t/2 ≤ 2+2*d+2*α-(1+2*d)/4-s/12 ∧
    2*(1+d)+g/3-s ≤ 2+2*d+2*α-2*s/3 ∧
    2+2*d+2*α-(1+2*d)/4-s/12 < 2-α ∧
    2+2*d+2*α-2*s/3 < 2-α := by
  have hf := h.first
  have hs := h.second
  unfold α at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- The zero-determinant cost reaches 2-α. This is a budget for the
combined loss in the squared estimate, not a separate allowance per factor. -/
theorem square_budget {b e : ℝ} (hb : b ≤ 2 - α) (he : e ≤ α/3) :
    (b+e)/2 ≤ 1-α/3 := by linarith

theorem Range.all_costs (h : Range d s) (hk : 0 ≤ k) (hK : k ≤ d+α)
    (hf : f = k+1-d) {e : ℝ} (he : e ≤ α/3) :
    let single := 1-α/3
    ((2*s+(1+d-s)-(α+s-f)-k+e)/2 ≤ single) ∧
    ((2*(1+d)-α-s+e)/2 ≤ single) ∧
    ((2*(1+d)-2*s+e)/2 ≤ single) ∧
    (f ≤ s+0.02 →
      (s+f+e)/2 ≤ single ∧
      (2*(f-1)+2*(1+d)+f/2-s+e)/2 ≤ single ∧
      (2*(f-1)+2*(1+d)-f/2+e)/2 ≤ single) ∧
    (∀ g t : ℝ, g ≤ α+s → (1+2*d-α-s)/2 ≤ t →
      (2*(1+d)+2*g/3-s-t/2+e)/2 ≤ single ∧
      (2*(1+d)+g/3-s+e)/2 ≤ single) := by
  subst f
  obtain ⟨_,_,_,_,hd,hg,hn⟩ := h.common hk hK
  exact ⟨square_budget hd.le he,square_budget hg he,square_budget hn he,
    fun hl => by
      obtain ⟨_,_,h₁,h₂,h₃⟩ := h.low_frequency hl
      exact ⟨square_budget (h₁.trans (by norm_num [α])) he,
        square_budget (h₂.trans (by norm_num [α])) he,
        square_budget (h₃.trans (by norm_num [α])) he⟩,
    fun _ _ h₁ h₂ => by
      obtain ⟨ha,hb,hc,hd⟩ := h.stationary h₁ h₂
      exact ⟨square_budget (ha.trans hc.le) he,square_budget (hb.trans hd.le) he⟩⟩

end PrimeGaps.Grouping
