import NDOrder

/-! The order bound H in the comparison may be real. Rounding down
costs a factor of two in the exponent and preserves the new window. -/
open Filter Real Topology FourSelmer.Natural FourSelmer.Sieve
noncomputable section
namespace FourSelmer.Smith

lemma sample_floor {H : ℝ} (u : 0 ≤ H) (sf : Bool) (d : ℤ) :
    d ∈ points sf ⌊H⌋₊ ↔ (d ≠ 0 ∧ (d.natAbs:ℝ) ≤ H) ∧ (sf = true → Squarefree d) := by
  rw [points_mem,Nat.le_floor_iff u]

structure Rounded (H : ℝ) : Prop where
  real : Change.Deep H
  disc : Change.Deep ⌊H⌋₊
  cmp : H ≤ (⌊H⌋₊:ℝ)^4

lemma rounded : ∀ᶠ H : ℝ in atTop, Rounded H := by
  have f := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_nat_floor_atTop (α:=ℝ))
  filter_upwards [Change.deep, f.eventually Change.deep, f.eventually (eventually_ge_atTop 2)]
    with H x y p
  change 2 ≤ (⌊H⌋₊:ℝ) at p
  have t : (⌊H⌋₊:ℝ) + 1 ≤ (⌊H⌋₊:ℝ)^2 := by nlinarith
  exact ⟨x,y,(Nat.lt_floor_add_one H).le.trans
    (t.trans (pow_le_pow_right₀ (by linarith : 1 ≤ (⌊H⌋₊:ℝ)) (by decide)))⟩

variable {H c : ℝ} {m : ℕ}
namespace Rounded

theorem speed_le (r : Rounded H) (p : 0 < c) :
    speed c ⌊H⌋₊ ≤ speed (c/2) H :=
  Change.speed_compare p r.disc r.real r.cmp

theorem window (r : Rounded H) (p : 0 < c) (w : allowed (c/2) H m) :
    allowed c ⌊H⌋₊ m := by
  have a := Change.log_compare r.disc r.real r.cmp
  have b : 0 ≤ triple ⌊H⌋₊ := zero_le_one.trans r.disc.three
  have e := rpow_le_rpow (zero_le_one.trans r.real.three) a (by norm_num : (0:ℝ) ≤ 1/4)
  rw [mul_rpow (by norm_num) b] at e
  have s : (2:ℝ) ^ (1/4:ℝ) ≤ √2 := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have j : delta (c/2)*√2 = delta c := by
    unfold delta
    rw [←sqrt_mul (by positivity),show c/2/8*2=c/8 by ring]
  unfold allowed at w ⊢
  refine w.trans ((mul_le_mul_of_nonneg_left e (delta_window (half_pos p)).1.le).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left s (delta_window (half_pos p)).1.le).trans_eq j)
    (rpow_nonneg b _)

end Rounded

#print axioms rounded
#print axioms Rounded.window
end FourSelmer.Smith
