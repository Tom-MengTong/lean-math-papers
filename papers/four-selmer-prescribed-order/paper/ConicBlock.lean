import ConicHarmonic
import ConicInversion

/-! Exact gcd fibres, enlarged after excluding the origin. The two
coordinate axes must be charged only once. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {m : ℕ} [NeZero m]

def scale (w : Pair m) := m.gcd (w.1.val.gcd w.2.val)
def block (m s : ℕ) [NeZero m] :=
  ((insert 0 (band m s)) ×ˢ (insert 0 (band m s))).erase (0 : Pair m)

def cost (N K : ℕ) (w : Pair m) := ‖arc N w.1‖ * ‖arc K w.2‖

theorem block_contains (s : ℕ) :
    ((univ.erase (0:Pair m)).filter fun w => scale w = s) ⊆ block m s := by
  intro w hw
  obtain ⟨hx,rfl⟩ := mem_filter.mp hw
  have hd : scale w ∣ w.1.val.gcd w.2.val := Nat.gcd_dvd_right _ _
  have h (u : ZMod m) (hu : scale w ∣ u.val) : u ∈ insert 0 (band m (scale w)) := by
    by_cases h : u = 0
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (band_mem.mpr ⟨h,hu⟩))
  exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_product.mpr
    ⟨h w.1 (hd.trans (Nat.gcd_dvd_left _ _)),h w.2 (hd.trans (Nat.gcd_dvd_right _ _))⟩⟩

theorem block_cost (m s N K : ℕ) [NeZero m] :
    ∑ w ∈ block m s, cost N K w =
      mass m s N * mass m s K + N * mass m s K + K * mass m s N := by
  let B := insert (0:ZMod m) (band m s)
  have hz : (0:Pair m) ∈ B ×ˢ B := by simp [B]
  have h1 : ∑ w ∈ B ×ˢ B, cost N K w =
      ((N:ℝ)+mass m s N) * ((K:ℝ)+mass m s K) := by
    rw [sum_product]
    have h0 : (0:ZMod m) ∉ band m s := by simp
    simp only [cost,← mul_sum,← sum_mul]
    unfold B mass
    rw [sum_insert h0,sum_insert h0]
    simp
  rw [← add_sum_erase _ (cost N K) hz] at h1
  have h0 : cost N K (0:Pair m) = (N:ℝ)*K := by simp [cost]
  rw [h0] at h1
  change (N:ℝ)*K + (∑ w ∈ block m s, cost N K w) = _ at h1
  linarith only [h1]

theorem mass_nonneg (m s N : ℕ) [NeZero m] : 0 ≤ mass m s N := by
  exact sum_nonneg fun _ _ => norm_nonneg _

theorem budget_nonneg (m : ℕ) [NeZero m] : 0 ≤ budget m := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.one_le
  have hx := Real.log_nonneg h
  unfold budget
  positivity

theorem block_weighted {s : ℕ} (hs : s ∣ m) (N K : ℕ) :
    Real.sqrt (s:ℝ) * (∑ w ∈ block m s, cost N K w) ≤
      (budget m)^2 + ((N:ℝ)+K)*budget m := by
  have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hs (NeZero.pos m)
  have h2 : Real.sqrt (s:ℝ) ≤ s := Real.sqrt_le_self_iff.mpr (.inr h1)
  have h3 := mass_nonneg m s N
  have h4 := mass_nonneg m s K
  have h5 := budget_nonneg m
  have h6 := (le_mul_of_one_le_left h4 h1).trans (mass_le hs K)
  rw [block_cost]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  calc
    _ = ((s:ℝ)*mass m s N)*mass m s K + N*((s:ℝ)*mass m s K) + K*((s:ℝ)*mass m s N) := by ring
    _ ≤ budget m*budget m + N*budget m + K*budget m := by
      have hh := mass_le hs N
      have hj := mass_le hs K
      gcongr
    _ = _ := by ring

#print axioms block_cost
#print axioms block_weighted
end
end FourSelmer.Conic
