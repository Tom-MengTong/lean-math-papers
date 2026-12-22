import NGAnchor
open Real Filter FourSelmer.Flip FourSelmer.Signs
noncomputable section
namespace FourSelmer.Gaussian

def cost (A : ℝ) := 2*shiftCost A+cap A

lemma shift_pos {A : ℝ} (ha : 0 ≤ A) : 0 < shiftCost A := by
  unfold shiftCost
  linarith [coeff_pos (A+1)]

lemma cap_le {A : ℝ} (ha : 0 ≤ A) : cap A ≤ cost A := by
  unfold cost
  linarith [shift_pos ha]

lemma cost_pos {A : ℝ} (ha : 0 ≤ A) : 0 < cost A := (cap_pos ha).trans_le (cap_le ha)

structure Accurate (A : ℝ) (h : ℕ) : Prop extends Interior A h where
  small : cost A * rate h ≤ 1
  tail : ∀ m, centralOrder A h m → losses h m ≤ 34*saving h (goal A)

theorem accurate {A : ℝ} (ha : 0 ≤ A) : ∀ᶠ h in atTop, Accurate A h := by
  filter_upwards [interior ha,rate_small (cost A),losses_small ha] with h H he ht
  exact ⟨H,he,ht⟩

variable {h m : ℕ} {A ξ : ℝ} {B : Type} [Fintype B] {b : B → ℝ} {t : B → ℕ}

theorem control (H : Accurate A h) (hx : centralOrder A h m) (T : Short h b t)
    (he : ξ ≤ 3*saving h (goal A)) :
    let g := anchor h m b t
    let z := density h (2*m)
    let e := finiteError A h m ξ g
    e ≤ cap A * scale h*z ∧ z ≤ 2*g-e := by
  intro g z e
  have l := anchor_main H.toInterior hx T
  have zp : 0 < z := density_pos H.pos _
  have q := mul_le_mul_of_nonneg_right H.small zp.le
  have s := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left H.sc (cap_pos H.nna).le) zp.le
  have w : 0 ≤ cap A*scale h*z := mul_nonneg (mul_nonneg (cap_pos H.nna).le H.sp.le) zp.le
  unfold cost at q
  change |g-z| ≤ shiftCost A * rate h*z at l
  rw [abs_le] at l
  have lo : 0 ≤ g := by linarith only [l.1,q,w,s,zp]
  have hi : g ≤ 2*z := by linarith only [l.2,q,w,s,zp]
  have err := finite_bound H.toInterior hx (H.tail m hx) he lo hi
  change e ≤ cap A * scale h*z at err
  exact ⟨err,by linarith only [q,s,err,l.1]⟩

lemma control_ratio (H : Accurate A h) {g z e : ℝ} (hz : 0 < z)
    (he : e ≤ cap A*scale h*z) (hl : z ≤ 2*g-e) :
    2*e/(2*g-e) ≤ 2*cap A*scale h := by
  rw [div_le_iff₀ (hz.trans_le hl)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 2*cap A*scale h from mul_nonneg (by linarith [cap_pos H.nna]) H.sp.le))
  linarith only [he]

#print axioms accurate
#print axioms control
end FourSelmer.Gaussian
