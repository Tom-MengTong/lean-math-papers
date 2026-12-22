import NGDecay

/-! Absorbing truncation errors uniformly in a central window. -/
open Real Filter FourSelmer.Flip FourSelmer.Signs
noncomputable section
namespace FourSelmer.Gaussian

variable {h m : ℕ} {A : ℝ}

def goal (A : ℝ) := index A + 1

lemma below_scale (H : Large h) (hx : centralOrder A h m) :
    saving h (goal A) ≤ scale h * density h (2*m) := by
  have pos := H.hp
  have v := density_lower H hx
  rw [goal,saving,pow_succ,one_div,mul_inv_rev,←one_div]
  exact mul_le_mul H.inv (by simpa only [one_div] using v) (by positivity) H.sp.le

def losses (h m : ℕ) :=
  cutoff h*(4/3*((2:ℝ)⁻¹)^(2*m-cutoff h)) + 2*tailBase (cutoff h)

lemma losses_small (ha : 0 ≤ A) :
    ∀ᶠ h in atTop, ∀ m, centralOrder A h m →
      losses h m ≤ 34 * saving h (goal A) := by
  filter_upwards [interior ha, rapid (goal A+1),rapid (goal A)] with h H e f m hx
  have t := e (2*m-cutoff h) (.inr (by have := (H.range hx).2;omega))
  have u := f (tailExp h) (.inl le_rfl)
  have v : (cutoff h:ℝ) ≤ h :=
    H.cut.2.1.trans (H.cut.2.2.trans (H.wide.trans
      ((le_mul_of_one_le_left H.rp.le (by linarith : 1 ≤ A+1)).trans H.band_room)))
  have k := mul_le_mul v t (by positivity) H.hp.le
  rw [mul_comm (h:ℝ), saving_succ H.pos] at k
  have w := saving_pos H.pos (goal A)
  unfold losses tailBase
  unfold tailExp at u
  linarith only [k,u,w]

def cap (A : ℝ) := 37+16*slope A
lemma slope_pos (ha : 0 ≤ A) : 0 < slope A := by unfold slope;linarith
lemma cap_pos (ha : 0 ≤ A) : 0 < cap A := by unfold cap;linarith [slope_pos ha]

def finiteError (A : ℝ) (h m : ℕ) (ξ g : ℝ) :=
  ξ + sliceError m (cutoff h) (2*(2*drift h (span A h)*g))

lemma finite_bound (H : Interior A h) (hx : centralOrder A h m)
    (hl : losses h m ≤ 34*saving h (goal A)) {ξ g : ℝ}
    (he : ξ ≤ 3*saving h (goal A)) (hg : 0 ≤ g) (hu : g ≤ 2*density h (2*m)) :
    finiteError A h m ξ g ≤ cap A * scale h * density h (2*m) := by
  have s := below_scale H.toLarge hx
  have a := mul_le_mul (H.toLarge.drift H.nna) hu hg
    (mul_nonneg (slope_pos H.nna).le H.sp.le)
  rw [finiteError,sliceError,cap]
  unfold losses at hl
  linarith only [hl,he,s,a]

#print axioms finite_bound
#print axioms losses_small
end FourSelmer.Gaussian
