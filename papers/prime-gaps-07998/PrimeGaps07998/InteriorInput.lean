import PrimeGaps07998.StripResponse
import PrimeGaps07998.ShellPotential

/-! Twelve entries have now been discharged. The remaining submatrix
consists of V and E. The large auxiliary constant below is only a common
dominator, not part of the limiting arithmetic coefficient. -/
noncomputable section
namespace PrimeGaps
open Filter Mesh

open Columns in
structure InteriorEntries (L : ℝ) (J : ℕ) (ε : ℝ) : Prop where
  VV : rowPair L J V V ≤ (∫ u in (0 : ℝ)..b, u) + ε
  VE : rowPair L J V E ≤ -slab (fun u => b - u) + ε
  EE : rowPair L J E E ≤ dE + 2 * slab (fun u => max (17 / 100 - u) 0) + ε

def InteriorInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ᶠ M : ℝ in atTop, InteriorEntries (Real.log M) J ε

def Mesh.budget (J : ℕ) (L : ℝ) := 1000000 / (J:ℝ) + 10000000 * (J:ℝ)^2 / L

theorem Mesh.eventually_budget {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, 0 < J ∧ ∀ᶠ M : ℝ in atTop, 10^9 ≤ Real.log M ∧
      budget J (Real.log M) ≤ ε := by
  have hj := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0,hj.eventually (eventually_ge_atTop (2000000/ε))]
    with J hJ hε
  refine ⟨hJ, ?_⟩
  have hj' : 0 < (J:ℝ) := by exact_mod_cast hJ
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10^9)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (20000000*(J:ℝ)^2/ε))]
    with M hm hb
  have hl : 0 < Real.log M := by linarith
  have h1 : 1000000 / (J:ℝ) ≤ ε/2 := by
    apply (div_le_iff₀ hj').mpr
    linarith only [(div_le_iff₀ he).mp hε]
  have h2 : 10000000 * (J:ℝ)^2 / Real.log M ≤ ε/2 := by
    apply (div_le_iff₀ hl).mpr
    linarith only [(div_le_iff₀ he).mp hb]
  exact ⟨hm,by unfold budget; linarith only [h1,h2]⟩

theorem Mesh.linear_budget {L C D : ℝ} {J : ℕ} (hl : 0 < L) (hj : 0 < J)
    (hc : C ≤ 1000000) (hd : D ≤ 10000000) :
    bill J L C D ≤ budget J L := by
  have h : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have hh : (J:ℝ) ≤ (J:ℝ)^2 := by nlinarith
  rw [budget,bill,← mul_div_assoc]
  exact add_le_add (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right (by
      linarith only [hh,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg J)]) hl.le)

theorem InteriorEntries.toMoving {L ε : ℝ} {J : ℕ} (h : InteriorEntries L J ε)
    (hL : 10^9 ≤ L) (hj : 0 < J) (he : budget J L ≤ ε) :
    MovingEntries L J ε := by
  have hl : 0 < L := by linarith
  have ha : 3 * bill J L 2 2835 ≤ ε :=
    (le_trans (le_of_eq (by unfold bill; ring))
      (linear_budget (C := 6) (D := 8505) hl hj (by norm_num) (by norm_num))).trans he
  have hb : 3 * bill J L 0 2644 ≤ ε :=
    (le_trans (le_of_eq (by unfold bill; ring))
      (linear_budget (C := 0) (D := 7932) hl hj (by norm_num) (by norm_num))).trans he
  have hd : bill J L 4 2835 ≤ ε := (linear_budget hl hj (by norm_num) (by norm_num)).trans he
  refine ⟨?_,?_,h.VV,h.VE,?_,h.EE,?_⟩
  · rw [AV_integral]
    linarith only [ha,Pair.AV hL hj]
  · linarith only [hd,Pair.AE hL hj]
  · linarith only [hb,Pair.VW hL hj]
  · linarith only [hd,Pair.EW hL hj]

theorem InteriorInput.toMoving (h : InteriorInput) : MovingInput := by
  intro ε he
  filter_upwards [h ε he,eventually_budget he] with J hJ hg
  filter_upwards [hJ,hg.2] with M hm hb
  exact hm.toMoving hb.1 hg.1 hb.2

end PrimeGaps
