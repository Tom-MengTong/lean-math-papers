import PrimeGaps07998.UnitGrid
import PrimeGaps07998.Energy
import PrimeGaps07998.Conclusion

/-!
# The ten non-unit entries and their exact consumer

CrossProof supplies these estimates. The moving shell is indexed by L
throughout. All entries on the e row are proved separately. The order of
limits in (C) is first M and then J.
-/
noncomputable section
open Finset Filter
namespace PrimeGaps

def mixedAW (K : ℕ) (L : ℝ) :=
  ∑ t ∈ oneStep K L, mass L t.1 * (1 - β + scale L t.1) * primeWeight L t.2

def mixedVW (K : ℕ) (L : ℝ) :=
  -∑ t ∈ oneStep K L, mass L t.1 * (b - scale L t.1) * primeWeight L t.2

theorem mixedAW_eq (K : ℕ) (L m : ℝ) :
    mixedAW K L = (1 - β) * (shellMoments K L m).S + (shellMoments K L m).zW := by
  simp only [mixedAW,shellMoments,tally,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem mixedVW_eq (K : ℕ) (L m : ℝ) :
    mixedVW K L = -b * (shellMoments K L m).S + (shellMoments K L m).zW := by
  simp only [mixedVW,shellMoments,tally,mul_sum,← sum_add_distrib,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

def rowPair (L : ℝ) (J : ℕ) (f g : Columns → Column) :=
  cost (cutoff L β) L (f (columnsAt L J)) (g (columnsAt L J))

open Columns in
/-- The ten statements proved by the asymptotic analysis of CROSS.
No input for the unit, shell mass or elementary geometric reductions. -/
structure CoreEntries (L : ℝ) (J : ℕ) (ε : ℝ) : Prop where
  AA : rowPair L J A A ≤
      (∫ u in (0 : ℝ)..b, ((1 - β + u) * (β - u + 2 * b - 2 * u))) + ε
  AV : (∫ y in (0 : ℝ)..b, ∫ u in (0 : ℝ)..y, (1 - β + 2 * u - y)) - ε ≤ rowPair L J A V
  AE : slab (fun u => 1 - β + u) - ε ≤ rowPair L J A E
  AW : rowPair L J A W ≤ mixedAW (cutoff L H) L + ε
  VV : rowPair L J V V ≤ (∫ u in (0 : ℝ)..b, u) + ε
  VE : rowPair L J V E ≤ -slab (fun u => b - u) + ε
  VW : mixedVW (cutoff L H) L - ε ≤ rowPair L J V W
  EE : rowPair L J E E ≤ dE + 2 * slab (fun u => max (17 / 100 - u) 0) + ε
  EW : -δ * dE - ε ≤ rowPair L J E W
  WW : rowPair L J W W ≤ rawWW (cutoff L H) L + ε

def qAt (J : ℕ) (M : ℝ) : ℝ :=
  let L := Real.log M
  let a := (columnsAt L J).total
  cost (cutoff L β) L a a

theorem CoreEntries.toTable {L ε : ℝ} {J : ℕ} (hc : CoreEntries L J ε)
    (hL : 10 ^ 9 ≤ L) (hJ : 0 < J) (hε : 0 ≤ ε) (he : gridError L J ≤ ε) :
    Table (cutoff L β) L (columnsAt L J) (shellMoments (cutoff L H) L (slab id)) ε := by
  obtain ⟨hee,heA,heV,heE,heW⟩ := unit_row hL hJ
  obtain ⟨hAA,hAV,hAE,hAW,hVV,hVE,hVW,hEE,hEW,hWW⟩ := hc
  rw [AA_integral] at hAA
  rw [AV_integral] at hAV
  rw [AE_integral] at hAE
  rw [VE_integral] at hVE
  rw [triangle_area] at hVV
  rw [mixedAW_eq _ _ (slab id)] at hAW
  rw [mixedVW_eq _ _ (slab id)] at hVW
  refine ⟨hee.le.trans (le_add_of_nonneg_right hε), (sub_le_sub_left he _).trans heA,
    heV.trans (by gcongr),heE.trans (by gcongr),(sub_le_sub_left he _).trans heW,
    hAA,hAV,hAE,hAW,hVV,hVE,hVW,hEE.trans ?_,hEW,hWW.trans ?_⟩
  · exact add_le_add_left EE_integral _
  · exact add_le_add_left (rawWW_bound _ (by linarith : 0 < L)) _

theorem CoreEntries.upper {M ε : ℝ} {J : ℕ} (hc : CoreEntries (Real.log M) J ε)
    (hL : 10 ^ 9 ≤ Real.log M) (hJ : 0 < J) (hε : 0 ≤ ε) (he : gridError (Real.log M) J ≤ ε) :
    qAt J M ≤ costBound + 29 * ε :=
  (hc.toTable hL hJ hε he).bound (shell_proved hL hε _) hε

/-- J is fixed before M tends to infinity. No varying-grid hypothesis. -/
def CrossInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ᶠ M : ℝ in atTop, CoreEntries (Real.log M) J ε

theorem small_grid_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, 0 < J ∧ ∀ᶠ M : ℝ in atTop,
      10 ^ 9 ≤ Real.log M ∧ gridError (Real.log M) J ≤ ε := by
  have hj := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0, hj.eventually (eventually_ge_atTop (2 / ε))]
    with J hJ hε
  refine ⟨hJ, ?_⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10 ^ 9)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (294 * J / ε))]
    with M hm hb
  have hl : 0 < Real.log M := by linarith
  have h₁ : 1 / (J : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hJ').mpr
    linarith only [(div_le_iff₀ he).mp hε]
  have h₂ : 147 * J / Real.log M ≤ ε / 2 := by
    apply (div_le_iff₀ hl).mpr
    linarith only [(div_le_iff₀ he).mp hb]
  exact ⟨hm, by unfold gridError; linarith only [h₁,h₂]⟩

theorem qAt_nonneg (J : ℕ) : ∀ᶠ M : ℝ in atTop, 0 ≤ qAt J M :=
  (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10 ^ 9))).mono
    fun _ hL => cost_nonneg hL _

theorem CrossInput.eventual {t : ℝ} (hc : CrossInput) (ht : costBound < t) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ M : ℝ in atTop, qAt J M ≤ t := by
  let ε := (t - costBound) / 29
  have he : 0 < ε := div_pos (sub_pos.mpr ht) (by norm_num)
  filter_upwards [hc ε he,small_grid_error he] with J h1 h2
  filter_upwards [h1,h2.2] with M hm hh
  exact (hm.upper hh.1 h2.1 he.le hh.2).trans_eq (by unfold ε; ring)

theorem CrossInput.lim_bound (hc : CrossInput) :
    (∀ᶠ J in atTop, IsBoundedUnder (· ≤ ·) atTop (qAt J)) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun J => limsup (qAt J) atTop) ∧
    limsup (fun J => limsup (qAt J) atTop) atTop ≤ costBound := by
  have hev : ∀ t, costBound < t →
      ∀ᶠ J in atTop, limsup (qAt J) atTop ≤ t := by
    intro t ht
    exact (hc.eventual ht).mono fun J hJ =>
      limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (qAt_nonneg J)) hJ
  have hpos : ∀ᶠ J in atTop, 0 ≤ limsup (qAt J) atTop := by
    filter_upwards [hc.eventual costBound_lt_costCap] with J hJ
    refine le_limsup_of_le (isBoundedUnder_of_eventually_le hJ) fun t ht => ?_
    obtain ⟨M,hp,hb⟩ := ((qAt_nonneg J).and ht).exists
    exact hp.trans hb
  have hub := isBoundedUnder_of_eventually_le (hev costCap costBound_lt_costCap)
  exact ⟨(hc.eventual costBound_lt_costCap).mono
    (fun _ h => isBoundedUnder_of_eventually_le h),hub,
    (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le atTop hpos) hub).mpr hev⟩

end PrimeGaps
