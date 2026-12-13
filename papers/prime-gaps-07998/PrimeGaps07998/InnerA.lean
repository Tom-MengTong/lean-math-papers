import PrimeGaps07998.LogMoment

/-!
# CROSS (A) with uniform, finite constants

The f,g indices are arbitrary bounded real arrays, allowed to depend on L.
No positivity or limiting shape is needed. In the diagonal correction
we sum over p first and use the 1/p bound for the mass divisible by p.
This avoids maximizing the correction at a single integer.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical LocalMass

variable {K : ℕ} {L t : ℝ} {f g : Column}

def Small (K : ℕ) (f : Column) : Prop := ∀ k ∈ ids K, |f k| ≤ 1

theorem abs_pair {s : Finset ℕ} (hs : s ⊆ ids K) (hl : 0 ≤ L)
    (hf : Small K f) (hg : Small K g) :
    |∑ k ∈ s, mass L k * f k * g k| ≤ ∑ k ∈ s, mass L k := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (mass_nonneg hl _)]
  exact (mul_le_of_le_one_right (mul_nonneg (mass_nonneg hl _) (abs_nonneg _))
    (hg k (hs hk))).trans (mul_le_of_le_one_right (mass_nonneg hl _) (hf k (hs hk)))

theorem diag_bound (hL : 100 ≤ L) (hK : Real.log K ≤ L) (hf : Small K f) (hg : Small K g) :
    |diag K L f g| ≤ 2 :=
  (abs_pair (Subset.refl _) (by linarith : 0 ≤ L) hf hg).trans (mass_total_le_two hL hK)

theorem charged_bound (hL : 100 ≤ L) (hK : Real.log K ≤ L) (hf : Small K f)
    (hg : Small K g) {p : ℕ} (hp : p.Prime) : |charged K L f g p| ≤ 2 / (p:ℝ) := by
  have hl : 0 ≤ L := by linarith
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have he : |charged K L f g p| ≤ divisibleMass K L p :=
    abs_pair (filter_subset _ _) hl hf hg
  refine he.trans ((le_div_iff₀ hpos).mpr ?_)
  rw [mul_comm]
  exact (divisible_bound hp.squarefree K hl).trans (mass_total_le_two hL hK)

theorem repeat_bound (hL : 100 ≤ L) (hK : Real.log K ≤ L) (hf : Small K f) (hg : Small K g) :
    |repeatCharge K L f g| ≤ 72 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ low K, 2 * charge p := by
      refine sum_le_sum fun p hp => ?_
      have ha := base_primes K p hp
      have h : 1 < (p:ℝ) := by exact_mod_cast ha.one_lt
      have hh := sub_pos.mpr h
      have hlog := Real.log_natCast_nonneg p
      rw [abs_mul,abs_of_nonneg hlog,abs_div,abs_of_pos hh]
      calc
        _ ≤ Real.log p * ((2/p) / (p-1)) := by
          gcongr
          exact charged_bound hL hK hf hg ha
        _ = 2 * (Real.log p / ((p:ℝ) * (p - 1))) := by rw [div_mul_eq_div_div]; ring
        _ ≤ _ := by
          unfold charge
          gcongr
          linarith
    _ ≤ _ := by rw [← mul_sum]; linarith only [charge_sum (base_primes K)]

theorem A_finite (hL : 100 ≤ L) (hK : Real.log K ≤ L) (h2 : (K:ℝ)^2 ≤ Real.exp (t*L))
    (hf : Small K f) (hg : Small K g) :
    |harm (cutoff L t) (R K L f) (R K L g) - main K L t f g| ≤
      8 * K^2 / Real.exp (t*L) + 74/L := by
  have hl : 0 < L := by linarith
  have hx := center_error hL hK (Real.exp_pos _) h2 hf hg
  refine (abs_sub_le _ (center K L (Real.exp (t*L)) f g) _).trans (add_le_add hx ?_)
  rw [center_decomposition K L t hl,add_sub_cancel_left,abs_div,abs_of_pos hl]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hl.le
  have hγ : |Real.eulerMascheroniConstant| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [Real.one_half_lt_eulerMascheroniConstant],
      by linarith [Real.eulerMascheroniConstant_lt_two_thirds]⟩
  rw [abs_mul]
  have he := mul_le_mul hγ (diag_bound hL hK hf hg) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  linarith only [he,repeat_bound hL hK hf hg]

theorem cutoff_log (hL : 0 < L) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Real.log (cutoff L u) ≤ L := by
  have h := (le_cutoff hL (cutoff_pos hL.le hu)).mp le_rfl
  rw [scale,div_le_iff₀ hL] at h
  exact h.trans (mul_le_of_le_one_left hL.le hu')

theorem cutoff_square (hL : 0 < L) (ht : 1/2 ≤ t) :
    (cutoff L H : ℝ)^2 ≤ Real.exp (t*L) := by
  have h : (cutoff L H:ℝ) ≤ Real.exp (H*L) := Nat.floor_le (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans ?_
  rw [sq,← Real.exp_add,Real.exp_le_exp,← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [H]; linarith) hL.le

/-- The paper uses t ∈ [1/2,1]. The upper restriction is not needed here. -/
theorem A (hL : 100 ≤ L) (ht : 1/2 ≤ t)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    |harm (cutoff L t) (R (cutoff L H) L f) (R (cutoff L H) L g) -
      main (cutoff L H) L t f g| ≤ 8 * Real.exp (-0.089*L) + 74/L := by
  have hl : 0 < L := by linarith
  have hK := cutoff_log hl (show 0 ≤ H by norm_num [H]) (by norm_num [H])
  refine (A_finite hL hK (cutoff_square hl ht) hf hg).trans (add_le_add_left ?_ _)
  have h : (cutoff L H:ℝ) ≤ Real.exp (H*L) := Nat.floor_le (Real.exp_pos _).le
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 8)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
    (Real.exp_pos _).le).trans ?_
  rw [sq,← Real.exp_add,← Real.exp_sub,Real.exp_le_exp,← add_mul,← sub_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [H]; linarith) hl.le

end PrimeGaps.Pair
