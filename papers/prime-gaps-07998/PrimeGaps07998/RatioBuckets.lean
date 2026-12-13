import PrimeGaps07998.GcdMass
import PrimeGaps07998.ReducedCount

/-! Fixed bins for the two-factor estimate. Equality of bins does not
imply equality of reduced fractions, and equal fractions need not be
the same ordered pair. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset

def slope (x : Pair) := (x.1:ℝ) / x.2

def bin (K R w : ℝ) (x : Pair) := ⌊slope x * R/(K*w)⌋₊
def bins (w : ℝ) := range (⌊2/w⌋₊+1)
def binSet (U : Finset Pair) (K R w : ℝ) (x : Pair) :=
  U.filter fun y => bin K R w y = bin K R w x

theorem bin_count {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) : ((bins w).card:ℝ) ≤ 3/w := by
  rw [bins,card_range,Nat.cast_add,Nat.cast_one]
  have hf := Nat.floor_le (show 0 ≤ 2/w by positivity)
  rw [le_div_iff₀ hw]
  linarith only [(le_div_iff₀ hw).mp hf,hw']

theorem det_eq {x y : Pair} (hx : 0 < x.2) (hy : 0 < y.2) :
    (det x y:ℝ) = (slope x - slope y)*x.2*y.2 := by
  unfold det slope
  push_cast
  field_simp

theorem dist_eq_slope {x y : Pair} (hx : 0 < x.2) (hy : 0 < y.2) :
    dist x y = |slope x - slope y| * x.2*y.2 := by
  rw [dist,det_eq hx hy,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (x.2:ℝ)),
    abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (y.2:ℝ))]

variable {K R w : ℝ} {U : Finset Pair} {x y : Pair}

theorem Box.bin_mem (h : Box U K R) (hw : 0 < w) (hx : x ∈ U) :
    bin K R w x ∈ bins w := by
  have hk := h.k
  have hr := h.r
  have hx' := h.snd_pos hx
  have he : slope x * R ≤ 2*K := by
    rw [slope,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul (h.fst x hx).2 (h.snd x hx).1 (by positivity) (by positivity)
  refine mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
  rw [div_le_div_iff₀ (by positivity) hw]
  linarith only [mul_le_mul_of_nonneg_right he hw.le]

theorem Box.bin_close (h : Box U K R) (hw : 0 < w) (hx : x ∈ U) (hy : y ∈ U)
    (he : bin K R w y = bin K R w x) :
    dist x y ≤ 4*w*(K*R) := by
  have hk := h.k
  have hr := h.r
  let f := fun x => slope x * R/(K*w)
  have hf (x : Pair) : (bin K R w x:ℝ) ≤ f x ∧ f x < bin K R w x + (1:ℝ) :=
    ⟨Nat.floor_le (by unfold slope; positivity),Nat.lt_floor_add_one _⟩
  have hu : |f x - f y| ≤ 1 := by
    obtain ⟨h1,h2⟩ := hf x
    obtain ⟨h3,h4⟩ := hf y
    rw [he] at h3 h4
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hd : |slope x-slope y| * R ≤ K*w := by
    unfold f at hu
    rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos (by positivity : 0 < R),
      abs_of_pos (by positivity : 0 < K*w),div_le_iff₀ (by positivity),one_mul] at hu
    exact hu
  rw [dist_eq_slope (h.snd_pos hx) (h.snd_pos hy)]
  calc
    _ ≤ |slope x - slope y| * (2*R)*(2*R) := by
      have hu₁ := (h.snd x hx).2
      have hu₂ := (h.snd y hy).2
      gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ R by positivity)]

theorem Box.zero_count (h : Box U K R) (hx : x ∈ U) (V : Finset Pair) (hv : V ⊆ U) :
    (V.filter fun y => det x y = 0).card ≤ 3 * g x := by
  have hx' := h.fst_pos hx
  have hm : ∀ y ∈ V, y.1 ≤ 2*x.1 := fun _ hy => h.same hx (hv hy)
  refine (card_le_card ?_).trans (red_card hx' V hm 0)
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
  rw [recover] at h₂
  exact mem_filter.mpr ⟨h₁,(mul_eq_zero.mp h₂).resolve_right (by have := g_pos hx';positivity)⟩

theorem Box.off_maps (h : Box U K R) (hw : 0 < w) (hx : x ∈ U)
    (hy : y ∈ (binSet U K R w x).filter (fun y => ¬det x y = 0)) :
    y ∈ U ∧ 0 < dist x y ∧ dist x y ≤ 4*w*(K*R) := by
  obtain ⟨hy',hn⟩ := mem_filter.mp hy
  obtain ⟨hy'',he⟩ := mem_filter.mp hy'
  exact ⟨hy'',abs_pos.mpr (by exact_mod_cast hn),h.bin_close hw hx hy'' he⟩

end PrimeGaps.Ratios
