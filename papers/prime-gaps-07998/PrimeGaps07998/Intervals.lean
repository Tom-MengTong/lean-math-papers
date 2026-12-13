import PrimeGaps07998.MassBound

/-! The exact logarithmic intervals of the manuscript. Their left ends are open.
The lower estimate for a prefix also applies to negative exponents. -/
noncomputable section
open Finset
namespace PrimeGaps

def cutoff (L y : ℝ) : ℕ := ⌊Real.exp (y * L)⌋₊
def band (L a b : ℝ) : Finset ℕ := Ioc (cutoff L a) (cutoff L b)

theorem cutoff_mono {L : ℝ} (hL : 0 ≤ L) : Monotone (cutoff L) := by
  intro a b hab
  exact Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hL))

theorem cutoff_pos {L y : ℝ} (hL : 0 ≤ L) (hy : 0 ≤ y) : 1 ≤ cutoff L y :=
  (Nat.one_le_floor_iff _).mpr (Real.one_le_exp (mul_nonneg hy hL))

theorem le_cutoff {L y : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n) :
    n ≤ cutoff L y ↔ scale L n ≤ y := by
  rw [cutoff, Nat.le_floor_iff (Real.exp_pos _).le, scale, div_le_iff₀ hL,
    Real.log_le_iff_le_exp (by exact_mod_cast hn : (0 : ℝ) < n)]

theorem mem_band {L a b : ℝ} {n : ℕ} (hL : 0 < L) :
    n ∈ band L a b ↔ 0 < n ∧ a < scale L n ∧ scale L n ≤ b := by
  rw [band, mem_Ioc]
  constructor
  · intro h
    have hn := lt_of_le_of_lt (Nat.zero_le _) h.1
    exact ⟨hn, lt_of_not_ge fun hg => (not_le.mpr h.1) ((le_cutoff hL hn).mpr hg),
      (le_cutoff hL hn).mp h.2⟩
  · rintro ⟨hn, h1, h2⟩
    exact ⟨lt_of_not_ge fun hg => (not_le.mpr h1) ((le_cutoff hL hn).mp hg),
      (le_cutoff hL hn).mpr h2⟩

theorem band_sum {L a b : ℝ} (hL : 0 ≤ L) (hab : a ≤ b) (f : Column) :
    ∑ n ∈ band L a b, f n =
      (∑ n ∈ Icc 1 (cutoff L b), f n) - ∑ n ∈ Icc 1 (cutoff L a), f n := by
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc_right (cutoff_mono hL hab))]
  congr 1
  ext n
  simp only [band, mem_Ioc, mem_sdiff, mem_Icc]
  omega

theorem mass_prefix_lower {L : ℝ} (hL : 0 < L) (y : ℝ) :
    y ≤ ∑ n ∈ Icc 1 (cutoff L y), mass L n := by
  have eq : ∀ k, mass L k = unscaled k / L := fun k => by
    rw [mass, unscaled, mul_comm L, div_mul_eq_div_div]
  simp only [eq, ← sum_div]
  apply (le_div_iff₀ hL).mpr
  have h := log_le_harmonic_floor _ (Real.exp_pos (y * L)).le
  rw [Real.log_exp] at h
  exact h.trans (unscaled_bounds _).1

theorem mass_prefix_upper {L y : ℝ} (hL : 0 < L) (hy : 0 ≤ y) :
    ∑ n ∈ Icc 1 (cutoff L y), mass L n ≤ y + 37 / L := by
  have eq : ∀ k, mass L k = unscaled k / L := fun k => by
    rw [mass, unscaled, mul_comm L, div_mul_eq_div_div]
  simp only [eq, ← sum_div]
  have h := harmonic_floor_le_one_add_log _ (Real.one_le_exp (mul_nonneg hy hL.le))
  rw [Real.log_exp] at h
  calc
    _ ≤ (1 + y * L + 36) / L := div_le_div_of_nonneg_right
      ((unscaled_bounds _).2.trans (add_le_add_left h 36)) hL.le
    _ = _ := by field_simp; ring

theorem mass_band_upper {L a t : ℝ} (hL : 0 < L) (hat : a ≤ t) (ht : 0 ≤ t) :
    ∑ n ∈ band L a t, mass L n ≤ t - a + 37 / L := by
  rw [band_sum hL.le hat]
  linarith only [mass_prefix_lower hL a, mass_prefix_upper hL ht]

theorem mass_band_lower {L a t : ℝ} (hL : 0 < L) (hat : a ≤ t) (ha : 0 ≤ a) :
    t - a - 37 / L ≤ ∑ n ∈ band L a t, mass L n := by
  rw [band_sum hL.le hat]
  linarith only [mass_prefix_lower hL t, mass_prefix_upper hL ha]

end PrimeGaps
