import PrimeGaps07998.PaidTerms

/-! Reduce genuine two-column sums to the signed paired floor discrepancies.
The relative order of the two tagged prefixes can be chosen before estimating
the discrepancy. Unit by unit is excluded throughout. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real Filter

def errSum (L t y z : ℝ) (K : Finset ℕ) (ν : Column) :=
  weight (cutoff L β) (cutoff L H) ν (lam L K) (scalePair discrepancy y z (exp (t*L)))

theorem finite_error {L t y z : ℝ} {K : Finset ℕ} {ν : Column} (ht : Tag L t K)
    (h : Regime L y z (exp (t*L))) (hg : Atom L ν ∨ ν = unitCol) :
    |form (cutoff L β) (interval y z) (pref L t K) ν - errSum L t y z K ν| ≤
      deltaCost L + floorCost L := by
  let N := cutoff L β
  let Q := cutoff L H
  let D := exp (t*L)
  have hk := ht.support h.pos.le
  have hv := atom_harm h.large hg
  have hc : Covers K (Icc 1 Q) := fun k hK => covers_Icc _ _ (hk hK)
  have hn := cutoff_mono h.pos.le ht.bounds.2
  let T := fun F => weight N Q ν (lam L K) (scalePair F y z D)
  have hid : T deficit = T discrepancy + T harmonicPart + T residue := by
    unfold T weight
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun B hb => ?_
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨h1,h2,h3,_⟩ := h.factors (mem_Icc.mp hb).1 hq
    simp only [D,scalePair,deficit_split h1 h2 h3,harmonicPart,mul_add]
  rw [reindex_form hc hn]
  change |T deficit - T discrepancy| ≤ _
  rw [hid,add_assoc,add_sub_cancel_left]
  exact (abs_add_le _ _).trans (add_le_add (h.harmonic_paid hk hv) (h.floor_paid hk hv))

theorem small_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, deltaCost L + floorCost L ≤ ε * exp L := by
  let d := H + 7/10
  have hd : 0 < 1-d := by norm_num [d,H]
  have he' := half_pos he
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (7 * Real.sqrt 10 * Real.sqrt 2 / (ε/2))),
    (tendsto_exp_mul_div_rpow_atTop 1 (1-d) hd).eventually
    (eventually_ge_atTop (192/(ε/2)))] with L hl ha hb
  have hp := zero_lt_one.trans_le hl
  have h0 := Real.sqrt_pos.mpr hp
  have h1 : deltaCost L ≤ ε/2 * exp L := by
    rw [deltaCost,div_le_iff₀ h0]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he').mp ha) (exp_pos L).le]
  have h2 : floorCost L ≤ ε/2 * exp L := by
    rw [Real.rpow_one,div_le_div_iff₀ he' hp] at hb
    have hh := mul_le_mul_of_nonneg_right hb (exp_pos (d*L)).le
    rw [mul_right_comm (exp _) (ε/2),← exp_add,show (1-d)*L+d*L=L by ring] at hh
    change 96 * (L+1) * exp (d*L) ≤ _
    linarith only [hh,mul_le_mul_of_nonneg_right hl (exp_pos (d*L)).le]
  linarith

def Oriented (L y z ε : ℝ) (f g : Column) : Prop :=
  ∃ (t : ℝ) (K : Finset ℕ), Tag L t K ∧
    (∀ d ∈ Icc 1 (cutoff L β), f d = pref L t K d) ∧
    |errSum L t y z K g| ≤ ε * exp L

def SignedFloors : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
    ∀ y z : ℝ, exp L ^ 2 / 2 ≤ y → y ≤ z → z ≤ 2 * exp L ^ 2 → z-y ≤ exp L →
    ∀ f g : Column, Atom L f → (Atom L g ∨ g = unitCol) →
      Oriented L y z ε f g ∨ Oriented L y z ε g f

theorem oriented_bound {L y z ε : ℝ} {f g : Column}
    (hr : ∀ t : ℝ, 4/5 ≤ t → t ≤ β → Regime L y z (exp (t*L)))
    (hg : Atom L g ∨ g = unitCol) (hf : Oriented L y z ε f g) :
    |form (cutoff L β) (interval y z) f g| ≤ deltaCost L + floorCost L + ε * exp L := by
  obtain ⟨t,K,ht,he,hs⟩ := hf
  have h := finite_error ht (hr t ht.bounds.1 ht.bounds.2) hg
  have e : form (cutoff L β) (interval y z) f g =
      form (cutoff L β) (interval y z) (pref L t K) g := by
    refine sum_congr rfl fun d hd => ?_
    rw [he d hd]
  rw [e]
  refine le_trans ?_ (add_le_add h hs)
  have hu := abs_add_le (form (cutoff L β) (interval y z) (pref L t K) g -
    errSum L t y z K g) (errSum L t y z K g)
  rwa [sub_add_cancel] at hu

theorem short_of_floors (hs : SignedFloors) : ShortPairs := by
  intro ε he
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually regime_eventually,
    Real.tendsto_log_atTop.eventually (small_cost (half_pos he)),
    Real.tendsto_log_atTop.eventually (hs _ (half_pos he))] with M hm hr hc hd
  rw [exp_log hm] at hd hc hr
  intro y z hy hz hz' hw f g hf hg
  have hr' (t : ℝ) := hr y z t hy hz hz' hw
  have h : |form (cutoff (log M) β) (interval y z) f g| ≤
      deltaCost (log M) + floorCost (log M) + ε/2 * exp (log M) := by
    rcases hd y z hy hz hz' hw f g hf hg with h|h
    · exact oriented_bound hr' hg h
    · rw [form_comm]
      exact oriented_bound hr' (Or.inl hf) h
  rw [exp_log hm] at h
  linarith

end PrimeGaps.Sharp
