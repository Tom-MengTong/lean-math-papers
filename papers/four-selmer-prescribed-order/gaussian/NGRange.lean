import NGShift

/-! Integer parameters for the binomial slice bound. -/
open Real Filter FourSelmer.Signs
noncomputable section
namespace FourSelmer.Gaussian

def cutoff (h : ℕ) := ⌊log h⌋₊
def span (A : ℝ) (h : ℕ) := ⌈(A+1)*radius h⌉₊
def slope (A : ℝ) := 2*A+5
def centralOrder (A : ℝ) (h m : ℕ) := |2*(m:ℝ)-2*h| ≤ A*radius h

variable {h m t : ℕ} {A : ℝ}

lemma Large.cut (H : Large h) :
    3 ≤ cutoff h ∧ (cutoff h:ℝ) ≤ log h ∧ log h ≤ (log h)^2 := by
  have a := H.log_ge
  exact ⟨Nat.le_floor (by norm_num; linarith),Nat.floor_le (by linarith),by nlinarith⟩

lemma Large.span_bounds (H : Large h) (ha : 0 ≤ A) :
    (A+1)*radius h ≤ span A h ∧ (span A h:ℝ) ≤ (A+2)*radius h := by
  have hr := H.rp
  have e := Nat.ceil_lt_add_one (show 0 ≤ (A+1)*radius h by positivity)
  exact ⟨Nat.le_ceil _,e.le.trans (by linarith [H.root])⟩

lemma Large.drift (H : Large h) (ha : 0 ≤ A) :
    Signs.drift h (span A h) ≤ slope A * scale h := by
  rw [Signs.drift,slope,scale,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [(H.span_bounds ha).2,H.root]) H.hp.le

lemma shifted_band (H : Large h) (hx : centralOrder A h m)
    (ht : 1 ≤ t) (hu : (t:ℝ) ≤ log h^2) :
    |((2*m+t-1:ℕ):ℝ)-2*m| ≤ log h^2 ∧
    |((2*m+t-1:ℕ):ℝ)-2*h| ≤ (A+1)*radius h := by
  have h₀ : |((2*m+t-1:ℕ):ℝ)-2*m| ≤ log h^2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m+t)]
    push_cast
    have tt : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    rw [abs_le];constructor <;> linarith [sq_nonneg (log h)]
  exact ⟨h₀,widen H hx h₀⟩

structure Interior (A : ℝ) (h : ℕ) : Prop extends Large h where
  nna : 0 ≤ A
  room : (A+2)*radius h ≤ h
  acc : 2*(A+1)*rate h ≤ 1
  approx : coeff (A+1) * scale h ≤ 1
  steps : 2*cutoff h*Signs.drift h (span A h) ≤ 1

theorem interior (ha : 0 ≤ A) : ∀ᶠ h in atTop, Interior A h := by
  filter_upwards [large,rate_small (A+2),rate_small (2*(A+1)),rate_small (coeff (A+1)),
    rate_small (2*slope A)] with h H e f i j
  refine ⟨H,ha,?_,f,(mul_le_mul_of_nonneg_left H.sc (coeff_pos _).le).trans i,?_⟩
  · have l := (mul_le_mul_of_nonneg_left H.sc (by positivity : 0 ≤ A+2)).trans e
    rwa [scale,←mul_div_assoc,div_le_iff₀ H.hp,one_mul] at l
  refine le_trans ?_ j
  rw [rate,show 2*slope A*((log h)^2*scale h) = (2*(log h)^2)*(slope A*scale h) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (H.cut.2.1.trans H.cut.2.2) (by norm_num))
    (H.drift ha) (drift_nonneg _ _) (by positivity)

namespace Interior
variable (H : Interior A h)
include H

lemma fits : span A h ≤ h := by exact_mod_cast (H.span_bounds H.nna).2.trans H.room
lemma band_room : (A+1)*radius h ≤ h := (H.span_bounds H.nna).1.trans
  ((H.span_bounds H.nna).2.trans H.room)
lemma range (hx : centralOrder A h m) :
    2*h+cutoff h ≤ 2*m+span A h ∧ h+cutoff h ≤ 2*m := by
  have a := (H.cut.2.1.trans H.cut.2.2).trans H.wide
  have b := (H.span_bounds H.nna).1
  have d := (abs_le.mp hx).1
  have e : 2*(h:ℝ)+cutoff h ≤ 2*m+span A h := by linarith
  have f : 2*h+cutoff h ≤ 2*m+span A h := by exact_mod_cast e
  have := H.fits
  omega
lemma upper (hx : centralOrder A h m) (ht : 1 ≤ t) (hu : (t:ℝ) ≤ log h^2) :
    2*m+t-1 ≤ 2*h+span A h := by
  have v := (abs_le.mp (shifted_band H.toLarge hx ht hu).2).2
  have u : ((2*m+t-1:ℕ):ℝ) ≤ 2*h+span A h := by linarith [(H.span_bounds H.nna).1]
  exact_mod_cast u
end Interior

#print axioms interior
#print axioms Interior.upper
end FourSelmer.Gaussian
