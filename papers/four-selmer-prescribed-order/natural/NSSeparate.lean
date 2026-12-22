import NSSparse

/-! Separation, uniform over the choice of sparse sample. Both the
height and the sparse parameter must be large, and both restrictions
on m must hold at once. -/
open Real Filter Topology FourSelmer.Sample FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.Natural

variable {P : ℕ → Measure} {C c A ε : ℝ}

theorem separated (hc : 0 < c) (hC : 0 ≤ C) (H : Approx P C c)
    (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ L : ℕ, ∀ N h : ℕ, L ≤ N → L ≤ h →
      ∀ (m : ℕ), allowed c N m → centralOrder A h m →
      ∀ {I : Type} [Fintype I] {a : I → ℝ} {x : I → Row} {z : ℝ},
      (∀ i, 0 ≤ a i) → Result A h m a x z →
      0 ≤ 1 - variation (byJ (P N) m) (sparse m a x) ∧
      1 - variation (byJ (P N) m) (sparse m a x) < ε := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have g := (speed_zero (half_pos hc)).comp t
  have p : 0 < ε/3 := by positivity
  have g' : Tendsto (fun n : ℕ => 16*(C*speed (c/2) n)) atTop (𝓝 0) := by
    simpa using (g.const_mul C).const_mul 16
  have b : Tendsto (fun h : ℕ => 2*cap A*rate h) atTop (𝓝 0) := by
    simpa using rate_zero.const_mul (2*cap A)
  have v : Tendsto (fun m : ℕ => 48*tiny m) atTop (𝓝 0) := by
    simpa using tiny_zero.const_mul 48
  obtain ⟨L₁,u⟩ := eventually_atTop.1 ((H.and (growing hc hC H)).and
    (((triple_grows.comp t).eventually (eventually_ge_atTop 0)).and
    (g'.eventually (gt_mem_nhds p))))
  obtain ⟨L₂,w⟩ := eventually_atTop.1 ((interior ha).and (b.eventually (gt_mem_nhds p)))
  obtain ⟨L₃,v'⟩ := eventually_atTop.1 (v.eventually (gt_mem_nhds p))
  refine ⟨L₁+L₂+2*L₃+20,?_⟩
  intro N h l r m f e I _ a x z h₀ R
  obtain ⟨⟨t₀,t₁⟩,t₂,t₃⟩ := u N (by omega)
  obtain ⟨hh,hs⟩ := w h (by omega)
  have h₁ := (hh.range e).2
  have h₂ : 48*tiny m < ε/3 := v' m (by omega)
  have y := order_distance t₀ (t₁ _ f).1 R h₀ (by omega)
  have z₁ := mul_le_mul_of_nonneg_left hh.sc
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (cap_pos ha).le)
  have z₂ : 16*(C*speed (c/2) N) < ε/3 := t₃
  have z₃ : 2*cap A*rate h < ε/3 := hs
  exact ⟨y.1,y.2.trans_lt (by linarith only [z₁,z₂,z₃,h₂,scale_risk hc hC t₂ f])⟩

#print axioms separated
end FourSelmer.Natural
