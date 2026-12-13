import PrimeGaps07998.ScalePrices

/-! The small-product branch needs neither smoothing nor a lower
bound on the truncation. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Real Ratios

variable {A R Y Z U L B D : ℝ} {s : Finset ℕ} {a b : ℤ}
  {W : ℤ → ℂ} {V : ℕ → ℂ}

theorem saw_one (hy : 0 ≤ Y) (hz : 0 ≤ Z) : |Sharp.saw Y Z| ≤ 1 := by
  rw [Sharp.saw,Sharp.hits,abs_le]
  constructor <;> linarith [Nat.floor_le hy,Nat.floor_le hz,
    Nat.lt_floor_add_one Y,Nat.lt_floor_add_one Z]

theorem side_count (h : Side s R) : (s.card:ℝ) ≤ 2*R := by
  have hr := h.pos
  have hs : s ⊆ Icc 1 ⌊2*R⌋₊ := by
    intro n hn
    obtain ⟨hl,hu⟩ := h.size n hn
    exact mem_Icc.mpr ⟨by exact_mod_cast hr.trans hl, Nat.le_floor hu⟩
  have he := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))

theorem row_count (h : Row A a b) : ((Icc a b).card:ℝ) ≤ 2*A := by
  have he := Osc.pad_card h.order 0
  simp only [Osc.pad,Nat.cast_zero,sub_zero,add_zero] at he
  linarith [h.pos,h.lo,h.hi]

theorem floors_trivial (h : Side s R) (row : Row A a b)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hv : ∀ r ∈ s, ‖V r‖ ≤ B) (hw : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    ‖floors Y Z W V a b s‖ ≤ B*D*(4*(A*R)) := by
  unfold floors
  have ha := row.pos
  have hr := h.pos
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ Icc a b ×ˢ s, B*D := by
      refine sum_le_sum (fun x hx => ?_)
      obtain ⟨hn,hr'⟩ := mem_product.mp hx
      have hn0 : 0 ≤ (x.1:ℝ) := zero_le_one.trans (ha.trans (row.lo.trans (Int.cast_le.mpr (mem_Icc.mp hn).1)))
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (by positivity) (saw_one
        (by positivity) (by positivity))).trans ?_
      rw [mul_comm]
      exact mul_le_mul (hv _ hr') (hw _ hn) (norm_nonneg _) hb
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul (row_count row) (side_count h) (by positivity)
        (by positivity)).trans_eq (by ring)

theorem product_bound (ha : 1 ≤ A) (hr : 1 ≤ R) (hs : Size A R U (exp L)) :
    A*R ≤ exp ((5/4)*L) := by
  have hp := zero_lt_one.trans_le ha
  have hu := hs.one
  have he : R^2*A*√A ≤ exp L^2 := by
    refine (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n:=6) hu)).trans ?_
    simpa only [mul_assoc] using hs.second
  have hs' : √A ≤ exp (L/2) := by
    rw [sqrt_le_left (exp_pos _).le,← exp_nat_mul,show ((2:ℕ):ℝ) * (L/2) = L by push_cast;ring]
    exact hs.le hp
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  calc
    _ = R^2*A*√A*√A := by rw [mul_assoc _ (√A),mul_self_sqrt hp.le];ring
    _ ≤ exp L^2*exp (L/2) := mul_le_mul he hs' (sqrt_nonneg _) (by positivity)
    _ = _ := by rw [← exp_nat_mul,← exp_nat_mul,← exp_add];push_cast;ring_nf

end PrimeGaps.Fejer
