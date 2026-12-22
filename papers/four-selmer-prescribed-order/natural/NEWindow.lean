import NEFloor

/-! The two height examples from the end of the manuscript. -/
open Filter Real Topology FourSelmer.Gaussian FourSelmer.Natural
noncomputable section
namespace FourSelmer.Smith

variable {c H A : ℝ} {h m : ℕ}

lemma fourth (p : 0<c) (t : 0 ≤ triple H) :
    allowed c H m ↔ (m:ℝ)^4 ≤ delta c ^ 4 * triple H := by
  have e : 0 ≤ delta c := (delta_window p).1.le
  rw [allowed,←pow_le_pow_iff_left₀ (Nat.cast_nonneg m)
    (mul_nonneg e (rpow_nonneg t _)) (by decide : (4:ℕ)≠0),mul_pow,
    ←rpow_mul_natCast t,show (1/4:ℝ)*↑(4:ℕ)=1 by norm_num,rpow_one]

lemma middle (t : Interior A h) (g : centralOrder A h m) :
    (h:ℝ)/2 ≤ m ∧ (m:ℝ) ≤ 2*h := by
  have v : 0 ≤ radius h := by unfold radius; positivity
  have e := t.band_room
  have r := abs_le.mp g
  constructor <;> linarith

def high (h : ℕ) := exp (exp (exp ((h:ℝ)^5)))
def low (h : ℕ) := exp (160*(h:ℝ)^2)

lemma high_exact (h : ℕ) : triple (high h) = (h:ℝ)^5 := by
  simp [triple,high]

theorem high_tends : Tendsto high atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_exp_atTop.comp (tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (by decide : (5:ℕ)≠0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))))

theorem low_tends : Tendsto low atTop atTop :=
  tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<160)
    ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))))

theorem cover (p : 0<c) (a : 0≤A) :
    ∀ᶠ h : ℕ in atTop, ∀ Y, (h:ℝ)^5 ≤ triple Y →
      ∀ m, centralOrder A h m → allowed c Y m := by
  have d := (delta_window p).1
  have l : Tendsto (fun n : ℕ => delta c^4 * (n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  filter_upwards [interior a,l.eventually (eventually_ge_atTop 16)] with n t s Y u k v
  rw [fourth p ((by positivity : 0 ≤ (n:ℝ)^5).trans u)]
  calc
    (k:ℝ)^4 ≤ (2*(n:ℝ))^4 := pow_le_pow_left₀ (by positivity) (middle t v).2 _
    _ = 16 * (n:ℝ)^4 := by ring
    _ ≤ (delta c^4 * n) * (n:ℝ)^4 := mul_le_mul_of_nonneg_right s (by positivity)
    _ = delta c^4 * (n:ℝ)^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left u (by positivity)

#print axioms cover
end FourSelmer.Smith
