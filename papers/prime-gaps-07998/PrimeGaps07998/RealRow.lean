import PrimeGaps07998.FloorCharge
import PrimeGaps07998.UnitReduction

/-! A real, natural-number statement of the complete two-endpoint estimate. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {L d s c C y z D : ℝ} {a b : ℕ} {w : ℕ → ℝ}
def row (Q : ℝ) := Icc ⌈Q⌉₊ ⌊2*Q⌋₊

theorem in_row {Q : ℝ} (hq : 1 ≤ Q) {n : ℕ} :
    n ∈ row Q ↔ Q ≤ n ∧ (n:ℝ) ≤ 2*Q := by
  rw [row,mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by linarith)]

theorem row_order {Q : ℝ} (hq : 1 ≤ Q) : ⌈Q⌉₊ ≤ ⌊2*Q⌋₊ := by
  have ht := Nat.ceil_lt_add_one (zero_le_one.trans hq)
  exact Nat.le_floor (by linarith)

theorem rat_row {Q : ℝ} (hq : 1 ≤ Q) : Ratios.Row Q ⌈Q⌉₊ ⌊2*Q⌋₊ :=
  ⟨hq,by simpa using Nat.le_ceil Q,by simpa using (Nat.floor_le (by linarith : 0 ≤ 2*Q)),
    Int.ofNat_le.mpr (row_order hq)⟩

theorem real_row (h : Fejer.Ends L y z) (h₀ : Basic L c) (hc : Strips.Law c C)
    (hg : Grouping.Range d s) (g : Plain L d s a b)
    (hd : 0 ≤ D) (hw : ∀ q ∈ row (p L s), |w q| ≤ D) :
    |∑ q ∈ row (p L s), ∑ m ∈ Icc a b, w q * kernel y z q m| ≤ D*flatCost C L := by
  have hq := pone (zero_le_one.trans h₀.big) (by linarith [hg.slo] : 0 ≤ s)
  have h₁ : ∀ q ∈ Icc (⌈p L s⌉₊:ℤ) ⌊2*p L s⌋₊, ‖(w q.toNat:ℂ)‖ ≤ D := by
    intro q hq'
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply hw
    rw [mem_Icc] at hq'
    rw [row,mem_Icc]
    omega
  have he := plain_floor h h₀ hc hg g (rat_row hq) hd h₁
  have eq : (↑(∑ q ∈ row (p L s), ∑ m ∈ Icc a b, w q * kernel y z q m):ℂ) =
      Fejer.floors y z (fun n => (w n.toNat:ℂ)) (fun _ => 1)
        ⌈p L s⌉₊ ⌊2*p L s⌋₊ (Icc a b) := by
    rw [← Fejer.natural_eq y z (fun n => (w n:ℂ)) (fun _ => 1)]
    simp only [row,Complex.ofReal_sum,Complex.ofReal_mul,Fejer.each,kernel,mul_one]
  rw [← eq,Complex.norm_real,Real.norm_eq_abs] at he
  exact he

end PrimeGaps.HB
