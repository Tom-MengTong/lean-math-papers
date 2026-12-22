import ConicInterval
import Mathlib.NumberTheory.Harmonic.Bounds

/-! L¹ mass on the nonzero frequencies divisible by a fixed divisor.
Both representatives of the distance to zero are charged. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {m : ℕ} [NeZero m]

def band (m s : ℕ) [NeZero m] := univ.filter fun u : ZMod m => u ≠ 0 ∧ s ∣ u.val

@[simp] theorem band_mem {u : ZMod m} {s : ℕ} : u ∈ band m s ↔ u ≠ 0 ∧ s ∣ u.val := by
  simp [band]

theorem neg_mem {s : ℕ} (hs : s ∣ m) (u : ZMod m) (hu : u ∈ band m s) : -u ∈ band m s := by
  obtain ⟨h0,hd⟩ := band_mem.mp hu
  have : NeZero u := ⟨h0⟩
  exact band_mem.mpr ⟨neg_ne_zero.mpr h0, by rw [ZMod.val_neg_of_ne_zero]; exact Nat.dvd_sub hs hd⟩

theorem band_harmonic {s : ℕ} (_hs : s ∣ m) :
    ∑ u ∈ band m s, (m:ℝ)/u.val ≤ ((m:ℝ)/s)*(1+Real.log m) := by
  let f := fun u : ZMod m => u.val / s - 1
  let g := fun i : ℕ => ((m:ℝ)/s) * ((↑(i+1):ℝ)⁻¹)
  have he : ∀ u ∈ band m s, u.val = s * (f u + 1) := by
    intro u hu
    obtain ⟨h0,hd⟩ := band_mem.mp hu
    have hv : u.val ≠ 0 := fun h => h0 (ZMod.val_injective m (by simpa using h))
    have h := Nat.mul_div_cancel' hd
    have hx : u.val / s ≠ 0 := by intro hz; simp [hz,hv.symm] at h
    rw [show f u + 1 = u.val / s from Nat.sub_add_cancel (Nat.pos_of_ne_zero hx),h]
  have hinj : Set.InjOn f (band m s) := by
    intro a ha b hb hab
    exact ZMod.val_injective m (by rw [he a ha,he b hb,hab])
  have hsub : (band m s).image f ⊆ range m := by
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.div_le_self _ _)) u.val_lt)
  calc
    _ = ∑ u ∈ band m s, g (f u) := by
      refine sum_congr rfl fun u hu => ?_
      have hh : (u.val:ℝ) = (s:ℝ) * (↑(f u+1):ℝ) := by exact_mod_cast he u hu
      unfold g
      rw [hh,div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv]
      ring
    _ = ∑ i ∈ (band m s).image f, g i := (sum_image hinj).symm
    _ ≤ ∑ i ∈ range m, g i := sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold g; positivity)
    _ ≤ _ := by
      unfold g
      rw [← mul_sum]
      have h := harmonic_le_one_add_log m
      unfold harmonic at h
      push_cast at h
      exact mul_le_mul_of_nonneg_left (by simpa using h) (by positivity)

def mass (m s N : ℕ) [NeZero m] := ∑ u ∈ band m s, ‖arc N u‖
def budget (m : ℕ) : ℝ := m * (2 * (1+Real.log m))

theorem mass_le {s : ℕ} (hs : s ∣ m) (N : ℕ) : s * mass m s N ≤ budget m := by
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hs (NeZero.pos m))
  have h := sum_le_sum (s:=band m s) fun u hu => arc_pair N u (band_mem.mp hu).1
  rw [sum_add_distrib] at h
  have eq : (∑ u ∈ band m s, (m:ℝ)/(-u).val) = ∑ u ∈ band m s, (m:ℝ)/u.val :=
    sum_bij' (fun u _ => -u) (fun u _ => -u) (neg_mem hs) (neg_mem hs)
      (fun u _ => neg_neg u) (fun u _ => neg_neg u) (fun _ _ => rfl)
  rw [eq] at h
  have hh := band_harmonic hs
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add hh hh)) (Nat.cast_nonneg s)).trans_eq ?_
  unfold budget
  field_simp
  ring

#print axioms band_harmonic
#print axioms mass_le
end
end FourSelmer.Conic
