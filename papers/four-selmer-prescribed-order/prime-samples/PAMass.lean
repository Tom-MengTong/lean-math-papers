import PABV
import PARange

/-! Uniformity in the reduced residue, the sign of the slope and
the changing offset. The two constants are deliberately coarse. -/
open Finset Real Filter Topology
namespace FourSelmer.PrimeSample
noncomputable section

def density (M : ℕ) : ℝ := (M.totient:ℝ)⁻¹ / 16

theorem density_pos (M : ℕ) [NeZero M] : 0 < density M := by
  have h := Nat.totient_pos.mpr (NeZero.pos M)
  unfold density
  positivity

lemma cells_large (M : ℕ) [NeZero M] :
    ∀ᶠ x : ℝ in atTop, ∀ a : ZMod M, IsUnit a →
      4*density M*x ≤ ((cell a x).card:ℝ)*log x := by
  have h (a : (ZMod M)ˣ) : ∀ᶠ x : ℝ in atTop,
      4*density M*x ≤ ((cell (a:ZMod M) x).card:ℝ)*log x := by
    have L := half_interval_limit (A:={(a:ZMod M)}) (by
      intro b hb
      rw [mem_singleton] at hb
      exact hb.symm ▸ a.isUnit)
    rw [card_singleton,Nat.cast_one,one_mul] at L
    have hp := density_pos M
    have t : 4 * density M < (M.totient:ℝ)⁻¹/2 := by
      unfold density at *
      linarith
    filter_upwards [L.eventually_const_le t,eventually_gt_atTop (0:ℝ)] with x e hx
    exact (le_div_iff₀ hx).mp e
  filter_upwards [Filter.eventually_all.mpr h] with x e
  rintro _ ⟨a,rfl⟩
  exact e a

lemma absorption {A δ : ℝ} (ha : 0 ≤ A) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      (2*errorSum x + A*x/(trim x:ℝ)) * log x ≤ δ*x := by
  obtain ⟨c,hc,H⟩ := error_bound
  have ht := tendsto_log_atTop.comp tendsto_half
  filter_upwards [H,eventually_gt_atTop (2:ℝ),
    ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2*(2*c+A)/δ))] with x e hx hy h
  change 1 ≤ log (x/2) at hy
  change 2*(2*c+A)/δ ≤ log (x/2) at h
  have hl : 0 < log x := log_pos (by linarith)
  have hx0 : 0 < x := by linarith
  have hz : 0 < log (x/2) := by linarith
  have hb : log x ≤ 2*log (x/2) := by
    rw [log_div hx0.ne' (by norm_num)] at hy ⊢
    linarith [log_two_lt_d9]
  have r := div_le_div_of_nonneg_left (mul_nonneg ha hx0.le) (sq_pos_of_pos hz) (trim_lower x)
  calc
    _ ≤ (2*(c*x / log (x/2)^2) + A*x/log (x/2)^2)*log x := by gcongr
    _ ≤ (2*(c*x / log (x/2)^2) + A*x/log (x/2)^2)*(2*log (x/2)) := by gcongr
    _ = (2*(2*c+A)/log (x/2))*x := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mpr
      (by rw [mul_comm δ]; exact (div_le_iff₀ hd).mp h)) hx0.le

theorem sifted_lower (M : ℕ) [NeZero M] {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, ∀ (a : ZMod M) (l k : ℤ), Slice a x A l k →
      density M*x ≤ ((sifted a x l k).card:ℝ)*log x := by
  filter_upwards [eventually_gt_atTop (1:ℝ),cells_large M,trim_fits M,
    absorption hA (density_pos M)] with x hx u v w
  intro a l k S
  have hx' : 0 ≤ x := by linarith
  have b := S.budget hx' (mul_nonneg hA hx') (trim_pos x) v.1 v.2
  linarith only [mul_le_mul_of_nonneg_right b (log_pos hx).le, u a S.unit,w]

#print axioms cells_large
#print axioms absorption
#print axioms sifted_lower
end
end FourSelmer.PrimeSample
