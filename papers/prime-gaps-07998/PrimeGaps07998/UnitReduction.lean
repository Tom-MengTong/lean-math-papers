import PrimeGaps07998.RowCharge

/-! Uniform removal of both actual prefixes. The sole remaining analytic
column pairs a first tag with the exact unit. No asymptotic is assumed here. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real Filter
open scoped ArithmeticFunction
variable {L t s y z : ℝ} {ν : Column} {K J : Finset ℕ}

def doublePrice (L : ℝ) := 176000000000*L^6*exp (0.98*L)

theorem double_bound (ht : Tag L t K) (h : Regime L y z (exp (t*L))) (hf : Atom L ν) :
    |tailSum L t y z K ν| ≤ doublePrice L := by
  obtain ⟨s,J,hs,hν⟩ := hf
  have hL := h.pos
  have hs' := cutoff_mono hL.le hs.bounds.2
  have hV := cutV_height h ht s
  have h₁ := actual_cube (V:=1) h ht hs
    (by simpa using (one_le_exp_iff.mpr (by positivity : 0 ≤ 2*L)))
    (by
      have hn : 0 ≤ 2-t-s := by
        have ho := ht.bounds.2
        have ho' := hs.bounds.2
        unfold β at ho ho'
        linarith
      push_cast
      linarith [one_le_exp_iff.mpr (mul_nonneg hn hL.le)])
  have h₂ := actual_cube h ht hs hV (cutV_le h s)
  have hn : 0 ≤ outerCost L := by unfold outerCost;positivity
  rw [tail_rows ht hL.le]
  simp_rw [row_exact (hs.covers hL.le) hs' hν,mul_sub]
  rw [sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add
    ((log_total h ht hs).trans (mul_le_mul_of_nonneg_left h₁ hn))
    ((cut_total h ht hs).trans (mul_le_mul_of_nonneg_left h₂ hn))).trans_eq ?_)
  unfold outerCost doublePrice
  ring

theorem double_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, doublePrice L ≤ ε * exp L := by
  simpa only [doublePrice,one_mul] using
    power_absorb 6 (by norm_num : (0.98:ℝ) < 1) he 176000000000

def unitSum (L t y z : ℝ) (K : Finset ℕ) :=
  ∑ q ∈ Icc 1 (tagCap L t), lam L K q *
    ∑ k ∈ Ioc (cutoff L β) (top L t y), Λ k * kernel y z k q

theorem unit_eq (ht : Tag L t K) (hl : 0 ≤ L) (y z : ℝ) :
    tailSum L t y z K unitCol = unitSum L t y z K := by
  rw [tail_rows ht hl,unitSum]
  simp only [row,packed_unit _ (cutoff_pos hl (by norm_num [β] : 0 ≤ β))]

def UnitFloors : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
    ∀ y z t : ℝ, Regime L y z (exp (t*L)) →
    ∀ K : Finset ℕ, Tag L t K → |unitSum L t y z K| ≤ ε * exp L

theorem unit_iff_tail : UnitFloors ↔ TailFloors := by
  constructor
  · intro h ε he
    filter_upwards [h ε he,double_small he] with L hunit hsmall
    intro y z t hr K ν ht hv
    rcases hv with hf|rfl
    · exact (double_bound ht hr hf).trans hsmall
    · rw [unit_eq ht hr.pos.le]
      exact hunit y z t hr K ht
  · intro h ε he
    filter_upwards [h ε he] with L htail
    intro y z t hr K ht
    rw [← unit_eq ht hr.pos.le]
    exact htail y z t hr K unitCol ht (Or.inr rfl)

theorem unit_iff_short : UnitFloors ↔ ShortPairs := unit_iff_tail.trans tail_iff_short

end PrimeGaps.Sharp
