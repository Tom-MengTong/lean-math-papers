import PrimeGaps07998.TagRectangle

/-! The old and widened columns use their actual allowed scale and a unit companion. No enlargement to the common envelope inside the estimate. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {L c C t r y z : ℝ} {U : ℕ}

theorem price_pos (L : ℝ) : 0 < price L :=
  mul_pos (by norm_num) (mul_pos (pow_pos (bp _) _) (gp _))

theorem range_bound {n} (hn : n ∈ rangeV L r) : (n:ℝ) ≤ p L r :=
  (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (pos _ _).le)

theorem range_support (hl : 0 ≤ L) (hr : r ≤ 2) : Support L (rangeV L r) :=
  ⟨fun _ hn => (mem_Icc.mp hn).1,fun _ hn => (range_bound hn).trans (pmono hl hr)⟩

theorem unit_support (hl : 0 ≤ L) : Support L {1} := by
  constructor
  · simp
  · simpa using (pone hl (by norm_num : (0:ℝ) ≤ 2))

theorem plain_tag (h : Ready L c C) (be : Regime L y z (exp (t*L))) (g : Tag L t (Icc 1 U))
    (hh : Tags L t (Icc 1 U) {1}) :
    |unitSum L t y z (Icc 1 U)| ≤ price L := by
  have h₁ : ∀ q ∈ Icc 1 U, |lam L (Icc 1 U) q| ≤ B L :=
    fun q _ => (lam_limit be.large g q).trans (by linarith [h.big])
  have h₂ : ∀ q ∈ ({1}:Finset ℕ), |(fun _ : ℕ => (1:ℝ)) q| ≤ B L := by
    simpa using h.one
  unfold unitSum
  rw [restrict_lam L (g.covers h.lp.le) (covers_Icc U)]
  simpa only [Masks.pair,form,entry,sum_singleton,mul_one] using hh.actual h be h₁ h₂

theorem old_tag (h : Ready L c C) (be : Regime L y z (exp (t*L)))
    (hr : 0 ≤ r) (ht : PrimeGaps.c+r ≤ t) (hu : t ≤ β) :
    |unitSum L t y z (rangeV L r)| ≤ price L := by
  refine plain_tag h be (.old hr ht hu) ⟨range_support h.lp.le ?_,unit_support h.lp.le,?_⟩
  · unfold PrimeGaps.c at ht;unfold β at hu;linarith
  · intro a ha b hb
    rw [mem_singleton.mp hb]
    apply Allowed.old
    rw [Nat.cast_one,mul_one]
    exact (range_bound ha).trans (pmono h.lp.le (by unfold PrimeGaps.c at ht;linarith))

theorem wide_tag (h : Ready L c C) (be : Regime L y z (exp (t*L)))
    (hr : 3/100 ≤ r) (hr' : r ≤ 17/100) (ht : PrimeGaps.c+r ≤ t) (hu : t ≤ β) :
    |unitSum L t y z (rangeV L (wide r))| ≤ price L := by
  refine plain_tag h be (.wideRow hr hr' ht hu) ⟨range_support h.lp.le ?_,unit_support h.lp.le,?_⟩
  · unfold wide;linarith
  · intro a ha b hb
    exact Allowed.wide (r:=r) (by linarith) (by linarith) (by unfold PrimeGaps.c at ht;linarith)
      ((range_bound ha).trans (pmono h.lp.le (by unfold wide;linarith))) (mem_singleton.mp hb)

end PrimeGaps.HB
