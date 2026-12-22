import NGApply
import Affine

/-! The divisor estimate with the logarithm-squared threshold of Section 9. -/
open Finset Filter Real
noncomputable section
namespace FourSelmer.Gaussian

def badLabels (h : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) := P.filter fun p => high h (t p)
def labels (l k : ℤ) (p : ℕ) := (affineValue l k p).primeFactors.card

variable {h Y j : ℕ} {P B : Finset ℕ} {A X κ : ℝ} {l k : ℤ}

theorem divisor_threshold (a : AffineSample B P l k A X) (hp : A*X ≤ Y)
    (hY : Y ≤ 2^j) (h : ℕ) :
    ((badLabels h P (labels l k)).card:ℝ) * 2^⌊log h^2⌋₊ ≤ (Y:ℝ)*(1+j) := by
  have s : ∀ p ∈ P, affineValue l k p ∈ Ioc 0 Y := by
    intro p e
    exact mem_Ioc.mpr ⟨by have := a.positive p e; unfold affineValue;omega,
      Nat.cast_le.mp ((a.cutoffN p e).trans hp)⟩
  let w := ⌊log h^2⌋₊
  have d := many_bound (f:=affineValue l k) (affine_inj P a.slope a.positive) s hY (w*w)
  rw [Nat.sqrt_eq] at d
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)) d
  intro p e
  obtain ⟨u,v⟩ := mem_filter.mp e
  have z : w < labels l k p := (Nat.floor_lt (sq_nonneg _)).mpr v
  exact mem_filter.mpr ⟨u,by rw [←sq];exact Nat.pow_lt_pow_left z (by decide)⟩

lemma logSquare_saving (n : ℕ) :
    ∀ᶠ h : ℕ in atTop, ((2:ℝ)⁻¹)^⌊log h^2⌋₊ ≤ saving h n := by
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,t.eventually (eventually_ge_atTop (2*(n:ℝ)+1))] with h H e
  change 2*(n:ℝ)+1 ≤ log h at e
  apply dyadic H.pos
  linarith [Nat.lt_floor_add_one (log h^2),mul_le_mul_of_nonneg_right e
    (Real.log_natCast_nonneg h), H.log_ge]

def overhead (κ A : ℝ) := (A+1)*A*(4/κ)*(1+ceilingExponent κ)

lemma height_loss (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (hx : A+1 ≤ X) (hh : 1 ≤ height κ X) (a : AffineSample B P l k A X) :
    let h := height κ X
    ((badLabels h P (labels l k)).card:ℝ)*2^⌊log h^2⌋₊ ≤
      overhead κ A * (h:ℝ)^4 * P.card := by
  intro h
  have hv : 1 ≤ X := by linarith
  have hw : 0 < X := by linarith
  have ha : 0 < A := by linarith
  have lo := (le_mul_of_one_le_left hw.le hA).trans (Nat.le_ceil (A*X))
  have hi : (⌈A*X⌉₊:ℝ) ≤ (A+1)*X := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ A*X by positivity)]
  have t := (fits_range hk hu hv hh lo (hi.trans (by nlinarith))).2
  have v := divisor_threshold a (Nat.le_ceil (A*X)) t h
  have d : (⌈A*X⌉₊:ℝ) ≤ (A+1)*A*log X*P.card :=
    hi.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left a.size (show 0 ≤ A+1 by positivity))
  have b : (⌈A*X⌉₊:ℝ) ≤ (A+1)*A*(4/κ*(h:ℝ)^2)*P.card :=
    d.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (height_bounds hk hv hh).2 (by positivity)) (by positivity))
  have j : 1+((ceilingExponent κ*h^2:ℕ):ℝ) ≤ (1+ceilingExponent κ)*(h:ℝ)^2 := by
    push_cast
    linarith [one_le_pow₀ (by exact_mod_cast hh : (1:ℝ) ≤ h) (n:=2)]
  exact v.trans ((mul_le_mul b j (by positivity) (by positivity)).trans_eq (by unfold overhead;ring))

#print axioms divisor_threshold
#print axioms height_loss
end FourSelmer.Gaussian
