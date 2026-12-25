import LocalSigns.Interfaces5a

set_option autoImplicit false

/-!
# From signs of tests to changes of sign

Proofs of `SignsToChanges`, `OpenSignEvent` and `ThresholdOrder`.
-/

open LocalSigns Filter Topology Set

namespace LocalSigns.SignsTools

/-- `Sc_I` only depends on the values on `I`. -/
lemma signChanges_congr_on {f g : ℝ → ℝ} {I : Set ℝ} (h : ∀ x ∈ I, f x = g x) :
    signChanges f I = signChanges g I := by
  refine signChanges_congr fun (r : ℕ) => ⟨?_, ?_⟩ <;> rintro ⟨l, hl, hI, hc⟩ <;>
    refine ⟨l, hl, hI, hc.imp_of_mem_imp fun (a b : ℝ) (ha : a ∈ l) (hb : b ∈ l) hab => ?_⟩
  · exact ⟨hab.1, by rw [← h a (hI a ha), ← h b (hI b hb)]; exact hab.2⟩
  · exact ⟨hab.1, by rw [h a (hI a ha), h b (hI b hb)]; exact hab.2⟩

theorem signsToChanges : SignsToChanges := by
  intro f g T c d B hT _hcd hg K φ hK hord hφ0 hφK hsign
  have h1 : (B : ℕ∞) ≤ signChanges f (Ioo c d) :=
    natCast_le_signChanges_of_integrals K hK hord φ hφ0 hφK hsign
  have h2 : signChanges (f ∘ fun x : ℝ => -(Real.log x) / T) (windowI c d T) =
      signChanges f (Ioo c d) := by
    apply signChanges_comp_of_strictAntiOn
    · intro x hx y hy hxy
      have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx.1
      have := Real.log_lt_log hx0 hxy
      simp only
      rw [div_lt_div_iff_of_pos_right hT]
      linarith
    · intro x hx
      have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx.1
      have h1 := Real.log_lt_log (Real.exp_pos _) hx.1
      have h2 := Real.log_lt_log hx0 hx.2
      rw [Real.log_exp] at h1 h2
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hT]; linarith
      · rw [div_lt_iff₀ hT]; linarith
    · intro v hv
      refine ⟨Real.exp (-(v * T)), ⟨?_, ?_⟩, ?_⟩
      · exact Real.exp_lt_exp.2 (by nlinarith [hv.2])
      · exact Real.exp_lt_exp.2 (by nlinarith [hv.1])
      · simp only [Real.log_exp]
        field_simp
  rw [signChanges_congr_on (g := f ∘ fun x : ℝ => -(Real.log x) / T) hg, h2]
  exact h1

/-- The tube lemma gives `OpenSignEvent` in any topological spaces. -/
theorem openSignEvent : OpenSignEvent := by
  intro E _ F _ H I _ _ f hf S hS
  set n : Set (E × F) := {p : E × F | ∀ h : H, ∃ i : I, 0 < f h i p.1 p.2} with hn_def
  have hn : IsOpen n := by
    have : n = ⋂ h : H, ⋃ i : I, {p : E × F | 0 < f h i p.1 p.2} := by
      ext p; simp [hn_def]
    rw [this]
    exact isOpen_iInter_of_finite fun (h : H) =>
      isOpen_iUnion fun (i : I) => isOpen_lt continuous_const (hf h i)
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  obtain ⟨u, v, _hu, hv, hSu, hav, huv⟩ :=
    generalized_tube_lemma hS isCompact_singleton hn (by
      rintro ⟨c, a'⟩ ⟨hc, ha'⟩
      rw [mem_singleton_iff] at ha'
      subst ha'
      exact ha c hc)
  refine ⟨v, fun (a' : F) (ha' : a' ∈ v) => ?_, hv, hav rfl⟩
  intro c hc h
  exact huv (Set.mk_mem_prod (hSu hc) ha') h

/-- `ThresholdOrder` from `KernelData.Hyp.threshold`: a representation `s^q g(s)` with
`g(0) = 1` forces `q ≥ ⌈(κ_j - 1)/2⌉`. -/
theorem thresholdOrder : ThresholdOrder := by
  intro m A W hW j b q hb ⟨g, hg, hg0, hq⟩
  obtain ⟨g', hg', hq'⟩ := hW.threshold j b hb
  have hle : ⌈(A.κ j - 1) / 2⌉ ≤ q := by
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌈(A.κ j - 1) / 2⌉ = q + ((k + 1 : ℕ) : ℤ) :=
      ⟨(⌈(A.κ j - 1) / 2⌉ - q - 1).toNat, by omega⟩
    have heq : g =ᶠ[𝓝[≠] (0 : ℂ)] fun s : ℂ => s ^ (k + 1) * g' s := by
      filter_upwards [hq, hq', self_mem_nhdsWithin] with s h1 h2 hs
      have hs' : s ≠ 0 := hs
      rw [h1, hk, zpow_add₀ hs', zpow_natCast, mul_assoc] at h2
      exact mul_left_cancel₀ (zpow_ne_zero q hs') h2
    have t1 : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      rw [← hg0]; exact hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun s : ℂ => s ^ (k + 1) * g' s) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have : Tendsto (fun s : ℂ => s ^ (k + 1) * g' s) (𝓝 0) (𝓝 ((0 : ℂ) ^ (k + 1) * g' 0)) :=
        ((continuous_pow (k + 1)).continuousAt.tendsto).mul hg'.continuousAt.tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique (t1.congr' heq) t2
    norm_num at this
  have h1 : (A.κ j - 1) / 2 ≤ ((⌈(A.κ j - 1) / 2⌉ : ℤ) : ℝ) := Int.le_ceil _
  have h2 : ((⌈(A.κ j - 1) / 2⌉ : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
  linarith


end LocalSigns.SignsTools
