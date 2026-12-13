import PrimeGaps07998.Collect
import PrimeGaps07998.MaskRank

/-! Restore the hard product condition with two strict comparisons of separate labels. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Masks
variable {α β : Type} {R : Finset α} {S : Finset β}
  {K : α → β → ℝ} {E U V : ℝ} {u : α → ℝ} {v : β → ℝ}

theorem scaled_pair (h : Bound R S K E) (hp : 0 < U) (hq : 0 < V)
    (hu : ∀ x ∈ R, |u x| ≤ U) (hv : ∀ y ∈ S, |v y| ≤ V) :
    |Masks.pair R S K u v| ≤ U*V*E := by
  classical
  let a (x) := if x ∈ R then u x/U else 0
  let b (y) := if y ∈ S then v y/V else 0
  have ha (x) : |a x| ≤ 1 := by
    unfold a;split
    · rw [abs_div,abs_of_pos hp]
      exact (div_le_one hp).mpr (hu x ‹_›)
    · simp
  have hb (y) : |b y| ≤ 1 := by
    unfold b;split
    · rw [abs_div,abs_of_pos hq]
      exact (div_le_one hq).mpr (hv y ‹_›)
    · simp
  have he : Masks.pair R S K u v = U*V*Masks.pair R S K a b := by
    unfold Masks.pair
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    simp only [a,b,hx,hy,↓reduceIte]
    field_simp
  rw [he,abs_mul,abs_of_pos (mul_pos hp hq)]
  exact mul_le_mul_of_nonneg_left (h a b ha hb) (mul_pos hp hq).le

theorem gate_bound (h : Bound R S K E) {k : ℕ} (hk : R.card < 2^k)
    (f : α → ℕ) (g : β → ℕ) (hf : ∀ x ∈ R, 0 < f x) (N T : ℕ) :
    Bound R S (fun x y => gate N T (f x*g y)*K x y) (k*E+k*E) := by
  have hh (l : ℕ) : Bound R S (Masks.mask (fun x y => l < f x*g y) K) (k*E) := by
    refine (h.compare hk (fun x => (l:ℝ)/f x) (fun y => (g y:ℝ))).congr ?_
    intro x hx y _
    have he : (l:ℝ)/f x < g y ↔ l < f x*g y := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (hf x hx)),mul_comm]
      exact_mod_cast Iff.rfl
    unfold Masks.mask
    by_cases hx : l < f x * g y <;> simp [he,hx]
  refine ((hh N).sub (hh (max N T))).congr ?_
  intro x _ y _
  simp only [Masks.mask,gate,mem_Ioc]
  split_ifs <;> first | omega | ring

end PrimeGaps.HB
