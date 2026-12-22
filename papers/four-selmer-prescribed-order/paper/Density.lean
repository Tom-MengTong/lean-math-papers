import PaperPool

/-! Relate the actual interval and the real cutoffs to the fixed-progression PNT. -/

open Finset Real Filter Topology
namespace FourSelmer
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)}

def fixedPrimes (a : ZMod M) (x : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ p ≡ a.val [MOD M]

private theorem fixed_le_window {a : ZMod M} (ha : a ∈ A) (h : ℕ) :
    (fixedPrimes a (cutoff h)).card ≤
      (fixedPrimes a (cutoff h/2)).card + (window A h).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  obtain ⟨ht,he,hm⟩ := mem_filter.mp hp
  rw [mem_union]
  by_cases hw : (p:ℝ) ≤ cutoff h/2
  · exact Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(mem_Ioc.mp ht).1,Nat.le_floor hw⟩,he,hm⟩)
  · right
    have hcast : (p : ZMod M) = a :=
      ((ZMod.natCast_eq_natCast_iff p a.val M).mpr hm).trans (ZMod.natCast_zmod_val a)
    refine (mem_primePool A _ _ p).mpr ⟨he,lt_of_not_ge hw,?_,hcast.symm ▸ ha⟩
    exact (Nat.cast_le.mpr (mem_Ioc.mp ht).2).trans (Nat.floor_le (exp_pos _).le)

private theorem window_logs (h : ℕ) (hh : 1 ≤ h) :
    log (cutoff h) = 80*h ∧ 79*h ≤ log (cutoff h/2) := by
  obtain ⟨h₁,h₂⟩ := lower_endpoint hh
  exact ⟨log_exp _,(exp_le_exp.mp (h₁.trans_eq (exp_log (by linarith)).symm))⟩

/-- One fixed reduced class suffices for the entire union. We use only
90% and 110% inequalities, without a uniform-in-modulus error term. -/
theorem density_from_limit {a : ZMod M} (ha : a ∈ A)
    (hpnt : Tendsto (fun x : ℝ =>
      ((fixedPrimes a x).card : ℝ) * log x / x) atTop (𝓝 (M.totient : ℝ)⁻¹)) :
    ∀ᶠ h : ℕ in atTop,
      cutoff h ≤ (400*(M.totient : ℝ))*h*(window A h).card := by
  have hφ : 0 < (M.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  let d := (M.totient:ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hφ
  have hx : ∀ᶠ x : ℝ in atTop,
      9/10*d ≤ ((fixedPrimes a x).card : ℝ)*log x / x ∧
      ((fixedPrimes a x).card : ℝ)*log x / x ≤ 11/10*d := by
    filter_upwards [hpnt.eventually (Icc_mem_nhds
      (show 9/10*d < d by linarith) (show d < 11/10*d by linarith))] with x hh
    exact hh
  obtain ⟨x₀,h₀⟩ := eventually_atTop.1 hx
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop ⌈x₀⌉₊] with h hh hx'
  have hz : 0 < cutoff h := exp_pos _
  have hhalf : x₀ ≤ cutoff h/2 := by
    have h1 : x₀ ≤ h := (Nat.le_ceil x₀).trans (Nat.cast_le.mpr hx')
    refine h1.trans (le_trans ?_ (lower_endpoint hh).1)
    linarith [Nat.cast_nonneg (α:=ℝ) h,add_one_le_exp (79*h:ℝ)]
  have hm := (le_div_iff₀ hz).mp (h₀ _ (hhalf.trans (half_le_self hz.le))).1
  have hn := (div_le_iff₀ (half_pos hz)).mp (h₀ _ hhalf).2
  obtain ⟨hl,hr⟩ := window_logs h hh
  rw [hl] at hm
  have hn' := (mul_le_mul_of_nonneg_left hr
    (Nat.cast_nonneg (α:=ℝ) (fixedPrimes a (cutoff h/2)).card)).trans hn
  have hw := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (fixed_le_window ha h)) (Nat.cast_nonneg (α:=ℝ) h)
  rw [Nat.cast_add] at hw
  have hres : d*cutoff h ≤ 400*h*(window A h).card := by
    linarith only [hm,hn',hw,mul_nonneg hd.le hz.le]
  unfold d at hres
  rw [inv_mul_le_iff₀ hφ] at hres
  exact hres.trans (le_of_eq (by ring))

#print axioms density_from_limit
end
end FourSelmer
