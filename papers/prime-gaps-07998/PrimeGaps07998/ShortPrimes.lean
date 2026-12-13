import PrimeGaps07998.BoxCount
import Mathlib.NumberTheory.PrimeCounting

/-! This is the remaining classical outer input, with literal floors at
both ends and a real starting point. No uniformity in the slack is needed. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Wings
open Finset Filter

def slice (y : ℝ) := Nat.primesLE ⌊y + Real.sqrt y⌋₊ \ Nat.primesLE ⌊y⌋₊

theorem slice_card (y : ℝ) : (slice y).card =
    Nat.primeCounting ⌊y + Real.sqrt y⌋₊ - Nat.primeCounting ⌊y⌋₊ := by
  have h := Nat.primesLE_mono (Nat.floor_mono (show y ≤ y + Real.sqrt y from
    le_add_of_nonneg_right (Real.sqrt_nonneg y)))
  rw [slice,card_sdiff_of_subset h,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]

theorem mem_slice {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : n ∈ slice y ↔ Box y n ∧ n.Prime := by
  rw [slice,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff (by positivity),
    Nat.le_floor_iff hy]
  constructor
  · rintro ⟨⟨hle,hp⟩,hn⟩
    exact ⟨⟨lt_of_not_ge (fun h => hn ⟨h,hp⟩),hle⟩,hp⟩
  · rintro ⟨⟨hlt,hle⟩,hp⟩
    exact ⟨⟨hle,hp⟩,fun h => (not_le.mpr hlt) h.1⟩

def ShortPrimes : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℝ in atTop,
    ((Nat.primeCounting ⌊y + Real.sqrt y⌋₊ - Nat.primeCounting ⌊y⌋₊ : ℕ) : ℝ) ≤
      (36/11 + δ) * Real.sqrt y / Real.log y

theorem short_iff : ShortPrimes ↔ PrimeBoxes := by
  constructor
  · intro h δ hd
    filter_upwards [h δ hd,eventually_ge_atTop 0] with y hy h0 S hs hp
    rw [← slice_card] at hy
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hy
    exact fun n hn => (mem_slice h0 n).mpr ⟨hs n hn,hp n hn⟩
  · intro h δ hd
    filter_upwards [h δ hd,eventually_ge_atTop 0] with y hy h0
    rw [← slice_card]
    exact hy _ (fun n hn => ((mem_slice h0 n).mp hn).1)
      (fun n hn => ((mem_slice h0 n).mp hn).2)

end PrimeGaps.Wings
