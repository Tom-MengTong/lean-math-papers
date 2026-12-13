import PrimeGaps07998.JointMoment

/-!
# Exact cutoff of the harmonic measure on a pair of divisor progressions

The cutoff is real. Equality at its upper end is included. The floor
error is charged to each ordered pair before taking the total.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset

theorem floor_error {y : ℝ} (hy : 1 ≤ y) :
    |(harmonic ⌊y⌋₊ : ℝ) - (Real.log y + Real.eulerMascheroniConstant)| ≤ 2 / y := by
  have hn := (Nat.one_le_floor_iff y).mpr hy
  have hn0 : ⌊y⌋₊ ≠ 0 := Nat.ne_of_gt hn
  have h : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hn
  have h0 := zero_lt_one.trans_le h
  have hy' := zero_lt_one.trans_le hy
  have ha := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant ⌊y⌋₊
  have hb := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' ⌊y⌋₊
  rw [Real.eulerMascheroniSeq] at ha
  rw [Real.eulerMascheroniSeq',ite_eq_right hn0] at hb
  have hx := Real.log_le_log h0 (Nat.floor_le hy'.le)
  have hz := Real.log_le_log hy' (Nat.lt_floor_add_one y).le
  have hl : Real.log ((⌊y⌋₊:ℝ)+1) - Real.log ⌊y⌋₊ ≤ 2 / y := by
    rw [← Real.log_div (by positivity) h0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith [Nat.lt_floor_add_one y]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def overlap (X : ℝ) (q r : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, if q ∣ n ∧ r ∣ n then (n:ℝ)⁻¹ else 0

theorem overlap_eq (X : ℝ) {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    overlap X q r = (harmonic ⌊X / (q.lcm r)⌋₊ : ℝ) / (q.lcm r) := by
  have he : ∀ n, q ∣ n ∧ r ∣ n ↔ (q.lcm r) ∣ n := fun _ =>
    ⟨fun h => Nat.lcm_dvd h.1 h.2,fun h =>
      ⟨(Nat.dvd_lcm_left _ _).trans h,(Nat.dvd_lcm_right _ _).trans h⟩⟩
  rw [Nat.floor_div_natCast]
  simp only [overlap,he,← sum_filter,sum_multiples_div (Nat.lcm_pos hq hr),
    harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_mul,mul_inv, div_eq_mul_inv,sum_mul]

def approx (X : ℝ) (e : ℕ) : ℝ :=
  (Real.log X + Real.eulerMascheroniConstant - Real.log e) / e

theorem overlap_error {X : ℝ} {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (he : (q.lcm r : ℝ) ≤ X) : |overlap X q r - approx X (q.lcm r)| ≤ 2 / X := by
  have h : 0 < (q.lcm r : ℝ) := by exact_mod_cast Nat.lcm_pos hq hr
  have hx := h.trans_le he
  have hi := floor_error ((one_le_div h).mpr he)
  rw [Real.log_div hx.ne' h.ne'] at hi
  rw [overlap_eq X hq hr,approx,← sub_div,abs_div,abs_of_pos h,div_le_iff₀ h]
  rw [div_div_eq_mul_div] at hi
  rw [div_mul_eq_mul_div]
  refine le_trans ?_ hi
  exact le_of_eq (by congr 1; ring)

def center (K : ℕ) (L X : ℝ) (f g : Column) :=
  ∑ q ∈ ids K, ∑ r ∈ ids K, cf K L f q * cf K L g r * approx X (q.lcm r)

theorem exact_harm (K : ℕ) (L X : ℝ) (f g : Column) :
    harm ⌊X⌋₊ (R K L f) (R K L g) =
      ∑ q ∈ ids K, ∑ r ∈ ids K, cf K L f q * cf K L g r * overlap X q r := by
  unfold overlap
  rw [← distribute (Icc 1 ⌊X⌋₊) (fun n => n) (fun n => (n:ℝ)⁻¹)]
  exact sum_congr rfl fun n _ => by ring

theorem center_error {K : ℕ} {L X : ℝ} (hL : 100 ≤ L) (hK : Real.log K ≤ L)
    (_hx : 0 < X) (h2 : (K:ℝ)^2 ≤ X)
    {f g : Column} (hf : ∀ k ∈ ids K, |f k| ≤ 1) (hg : ∀ k ∈ ids K, |g k| ≤ 1) :
    |harm ⌊X⌋₊ (R K L f) (R K L g) - center K L X f g| ≤ 8 * K^2 / X := by
  rw [exact_harm,center,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ ids K, ∑ _r ∈ ids K, (8:ℝ) / X := by
      refine sum_le_sum fun q hq => ?_
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      have hq' := mem_Icc.mp hq
      have hr' := mem_Icc.mp hr
      have hl : (q.lcm r:ℝ) ≤ X := by
        refine le_trans ?_ h2
        exact_mod_cast (Nat.lcm_le_mul hq'.1 hr'.1).trans (by rw [sq]; exact Nat.mul_le_mul hq'.2 hr'.2)
      rw [← mul_sub,abs_mul,abs_mul]
      have ha : |cf K L f q| ≤ 2 := coeff_le_two (Subset.refl _) hL hK hf q
      have hb : |cf K L g r| ≤ 2 := coeff_le_two (Subset.refl _) hL hK hg r
      have hc := overlap_error hq'.1 hr'.1 hl
      calc
        _ ≤ 2*2*(2/X) := by gcongr
        _ = _ := by ring
    _ = _ := by simp [ids,Nat.card_Icc]; ring

end PrimeGaps.Pair
