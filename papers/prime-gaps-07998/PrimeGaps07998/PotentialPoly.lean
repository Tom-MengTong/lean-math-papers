import PrimeGaps07998.PotentialBase

/-! Rational coefficients for the discrete Rosser inequalities.
Each comparison is proved on the entire unit interval. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace PrimeGaps.Envelope

def B2 (x : ℝ) :=
  (57026 + 80500*x + 45125*x^2 + 15042*x^3 + 5641*x^4 + 2257*x^5 + 941*x^6 + 404*x^7 + 354*x^8)/100000
def sB2 (x : ℝ) :=
  (80500 + 90250*x + 45126*x^2 + 22564*x^3 + 11285*x^4 + 5646*x^5 + 2828*x^6 + 2832*x^7)/100000

theorem B2_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ B2 x := by
  unfold B2
  positivity

theorem sB2_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sB2 x := by
  unfold sB2
  positivity

theorem B2_step {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    (y-x)*sB2 x ≤ B2 y-B2 x := by
  unfold sB2 B2
  have h1 := power_lower hx hy 1
  have h2 := power_lower hx hy 2
  have h3 := power_lower hx hy 3
  have h4 := power_lower hx hy 4
  have h5 := power_lower hx hy 5
  have h6 := power_lower hx hy 6
  have h7 := power_lower hx hy 7
  norm_num at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1,h2,h3,h4,h5,h6,h7]

theorem sB2_bound {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    C-(2-x) ≤ (2-x)*sB2 x := by
  have ht := sub_nonneg.mpr hy
  rw [← sub_nonneg]
  convert (show (0:ℝ) ≤ (2*x^2 + 2*x^3 + 6*x^4 + 7*x^5 + 10*x^6 + 4*x^7 +
    2832*x^7*(1-x))/100000 by positivity) using 1
  unfold sB2 C
  ring

def B3 (x : ℝ) :=
  (10648 + 20334*x + 20056*x^2 + 4457*x^3 + 1115*x^4 + 298*x^5 + 83*x^6 + 24*x^7 + 11*x^8)/100000
def sB3 (x : ℝ) :=
  (20334 + 40112*x + 13371*x^2 + 4460*x^3 + 1490*x^4 + 498*x^5 + 168*x^6 + 88*x^7)/100000

theorem B3_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ B3 x := by
  unfold B3
  positivity

theorem sB3_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sB3 x := by
  unfold sB3
  positivity

theorem B3_step {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    (y-x)*sB3 x ≤ B3 y-B3 x := by
  unfold sB3 B3
  have h1 := power_lower hx hy 1
  have h2 := power_lower hx hy 2
  have h3 := power_lower hx hy 3
  have h4 := power_lower hx hy 4
  have h5 := power_lower hx hy 5
  have h6 := power_lower hx hy 6
  have h7 := power_lower hx hy 7
  norm_num at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1,h2,h3,h4,h5,h6,h7]

theorem sB3_bound {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    C-(3-x) ≤ (3-x)*sB3 x := by
  have ht := sub_nonneg.mpr hy
  rw [← sub_nonneg]
  convert (show (0:ℝ) ≤ (2 + 2*x + 1*x^2 + 9*x^3 + 10*x^4 + 4*x^5 + 6*x^6 + 8*x^7 +
    88*x^7*(1-x))/100000 by positivity) using 1
  unfold sB3 C
  ring

def A3 (x : ℝ) :=
  (10637 + 19009*x + 16585*x^2 + 8700*x^3 + 3429*x^4 + 1291*x^5 + 484*x^6 + 184*x^7 + 328*x^8)/100000
def sA3 (x : ℝ) :=
  (19009 + 33170*x + 26100*x^2 + 13716*x^3 + 6455*x^4 + 2904*x^5 + 1288*x^6 + 2624*x^7)/100000

theorem A3_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A3 x := by
  unfold A3
  positivity

theorem sA3_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sA3 x := by
  unfold sA3
  positivity

theorem A3_step {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    (y-x)*sA3 x ≤ A3 y-A3 x := by
  unfold sA3 A3
  have h1 := power_lower hx hy 1
  have h2 := power_lower hx hy 2
  have h3 := power_lower hx hy 3
  have h4 := power_lower hx hy 4
  have h5 := power_lower hx hy 5
  have h6 := power_lower hx hy 6
  have h7 := power_lower hx hy 7
  norm_num at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1,h2,h3,h4,h5,h6,h7]

theorem sA3_bound {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    B2 x ≤ (3-x)*sA3 x := by
  have ht := sub_nonneg.mpr hy
  rw [← sub_nonneg]
  convert (show (0:ℝ) ≤ (1 + 1*x + 5*x^2 + 6*x^3 + 8*x^4 + 19*x^6 + 3202*x^7 +
    2978*x^7*(1-x))/100000 by positivity) using 1
  unfold sA3 B2
  ring

def B4 (x : ℝ) :=
  (2000 + 2660*x + 2709*x^2 + 1834*x^3 + 888*x^4 + 350*x^5 + 127*x^6 + 45*x^7 + 35*x^8)/100000
def sB4 (x : ℝ) :=
  (2660 + 5418*x + 5502*x^2 + 3552*x^3 + 1750*x^4 + 762*x^5 + 315*x^6 + 280*x^7)/100000

theorem B4_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ B4 x := by
  unfold B4
  positivity

theorem sB4_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sB4 x := by
  unfold sB4
  positivity

theorem B4_step {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    (y-x)*sB4 x ≤ B4 y-B4 x := by
  unfold sB4 B4
  have h1 := power_lower hx hy 1
  have h2 := power_lower hx hy 2
  have h3 := power_lower hx hy 3
  have h4 := power_lower hx hy 4
  have h5 := power_lower hx hy 5
  have h6 := power_lower hx hy 6
  have h7 := power_lower hx hy 7
  norm_num at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1,h2,h3,h4,h5,h6,h7]

theorem sB4_bound {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    A3 x ≤ (4-x)*sB4 x := by
  have ht := sub_nonneg.mpr hy
  rw [← sub_nonneg]
  convert (show (0:ℝ) ≤ (3 + 3*x + 5*x^2 + 6*x^3 + 19*x^4 + 7*x^5 + 14*x^6 + 13*x^7 +
    608*x^7*(1-x))/100000 by positivity) using 1
  unfold sB4 A3
  ring

def A4 (x : ℝ) :=
  (2000 + 2662*x + 2875*x^2 + 2151*x^3 + 682*x^4 + 193*x^5 + 53*x^6 + 15*x^7 + 6*x^8)/100000
def sA4 (x : ℝ) :=
  (2662 + 5750*x + 6453*x^2 + 2728*x^3 + 965*x^4 + 318*x^5 + 105*x^6 + 48*x^7)/100000

theorem A4_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A4 x := by
  unfold A4
  positivity

theorem sA4_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sA4 x := by
  unfold sA4
  positivity

theorem A4_step {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    (y-x)*sA4 x ≤ A4 y-A4 x := by
  unfold sA4 A4
  have h1 := power_lower hx hy 1
  have h2 := power_lower hx hy 2
  have h3 := power_lower hx hy 3
  have h4 := power_lower hx hy 4
  have h5 := power_lower hx hy 5
  have h6 := power_lower hx hy 6
  have h7 := power_lower hx hy 7
  norm_num at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1,h2,h3,h4,h5,h6,h7]

theorem sA4_bound {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    B3 x ≤ (4-x)*sA4 x := by
  have ht := sub_nonneg.mpr hy
  rw [← sub_nonneg]
  convert (show (0:ℝ) ≤ (4*x + 6*x^2 + 2*x^3 + 17*x^4 + 9*x^5 + 19*x^6 + 4*x^7 +
    59*x^7*(1-x))/100000 by positivity) using 1
  unfold sA4 B3
  ring

end PrimeGaps.Envelope
