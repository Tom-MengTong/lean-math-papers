import PrimeGaps07998.PrimePower
import PrimeGaps07998.Geometry

/-! Left-endpoint columns V and E, on the actual three-part grid.
The outer cutoff on d is open on the left and closed on the right.
All prime powers are charged before summing over the cells. -/
noncomputable section
open Finset
open scoped ArithmeticFunction
namespace PrimeGaps

def cell (L y z : ℝ) (K : Finset ℕ) : Column := fun n =>
  if n ∈ band L (c + y) (c + z) then whole K L n else 0

def rangeV (L y : ℝ) : Finset ℕ := Icc 1 (cutoff L y)
def rangeE (L y : ℝ) : Finset ℕ := band L y (wide y)

/-- The annular definition of E is the subtraction in the paper. -/
theorem whole_E {L y : ℝ} (hL : 0 < L) (hy : 0 ≤ y) :
    whole (rangeE L y) L = whole (rangeV L (wide y)) L - whole (rangeV L y) L := by
  funext n
  exact band_sum hL.le (show y ≤ wide y by unfold wide; linarith)
    (fun k => mass L k * 1 * localFactor n k)

theorem cell_cost {L y z : ℝ} (hL : 0 < L) (hy : 0 ≤ y) (hz : z ≤ b) (K : Finset ℕ) :
    cost (cutoff L β) L unitCol (cell L y z K) =
    -density (band L (c + y) (c + z)) L * massSum K L +
      ∑ k ∈ K, mass L k * chargeAt k (band L (c + y) (c + z)) L := by
  let B := band L (c + y) (c + z)
  have sub : B ⊆ Icc 1 (cutoff L β) := fun n hn =>
    mem_Icc.mpr ⟨((mem_band hL).mp hn).1,
      (mem_Ioc.mp hn).2.trans (cutoff_mono hL.le (by unfold b at hz; linarith))⟩
  have h1 : 1 ∉ B := by
    intro h
    have hu := ((mem_band hL).mp h).2.1
    simp only [scale, Nat.cast_one,Real.log_one,zero_div] at hu
    unfold c at hu
    linarith
  have eq : (∑ n ∈ Icc 1 (cutoff L β), Λ n / L * cell L y z K n / n) =
      ∑ n ∈ B, Λ n / L * whole K L n / n := by
    rw [← inter_eq_right.mpr sub, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    change Λ n / L * (if n ∈ B then whole K L n else 0) / n = _
    split_ifs <;> simp
  rw [cost_unit (cutoff_pos hL.le (by norm_num [β])), eq, weighted_whole]
  have hzero : cell L y z K 1 = 0 := ite_eq_right h1
  rw [hzero]
  unfold B
  ring

theorem density_band_lower {L y z : ℝ} (hL : 0 < L) (hy : 0 ≤ y) (hyz : y ≤ z) :
    z - y - 9 / L ≤ density (band L (c + y) (c + z)) L := by
  have hy' : 0 ≤ c + y := add_nonneg (by norm_num [c]) hy
  have hz' : 0 ≤ c + z := add_nonneg (by norm_num [c]) (hy.trans hyz)
  have he : density (band L (c + y) (c + z)) L =
      density (Icc 1 (cutoff L (c + z))) L - density (Icc 1 (cutoff L (c + y))) L :=
    band_sum hL.le (by linarith) (fun n => Λ n / n / L)
  rw [he, show (9 : ℝ) / L = 2 / L + 7 / L by ring]
  linarith only [(density_cutoff hL hy').2, (density_cutoff hL hz').1]

theorem cell_bound {L y z u : ℝ} (hL : 10 ^ 9 ≤ L) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ b)
    {K : Finset ℕ} (hK : K ⊆ Icc 1 (cutoff L H)) (hm : u - 37 / L ≤ massSum K L) :
    cost (cutoff L β) L unitCol (cell L y z K) ≤ -(z - y) * u + 49 / L := by
  have hl : 0 < L := by linarith
  have h1 := massSum_le_one hL hK
  have h2 := mul_le_mul_of_nonneg_right (density_band_lower hl hy hyz) (massSum_nonneg hl K)
  have h3 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hyz)
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 9 / L)
  have h5 := mul_le_mul_of_nonneg_right
    (show z - y ≤ 1 by unfold b β c at hz; linarith) (by positivity : 0 ≤ 37 / L)
  have h6 : (∑ k ∈ K, mass L k * chargeAt k (band L (c + y) (c + z)) L) ≤ 3 / L := by
    apply le_trans _ (mul_le_of_le_one_left (b := 3 / L) (by positivity) h1)
    rw [massSum, sum_mul]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (chargeAt_moving hl hy hz (hK hk))
      (mass_nonneg hl.le k)
  rw [cell_cost hl hy hz, show (49 : ℝ) / L = 37 / L + 9 / L + 3 / L by ring]
  linarith only [h2,h3,h4,h5,h6]

def gridpoint (a w : ℝ) (i : ℕ) : ℝ := a + i * w

def block (L : ℝ) (J : ℕ) (a r : ℝ) (K : ℝ → Finset ℕ) : Column :=
  let w := (r - a) / J
  ∑ i ∈ range J, cell L (gridpoint a w i) (gridpoint a w (i + 1)) (K (gridpoint a w i))

def columnV (L : ℝ) (J : ℕ) : Column :=
  block L J 0 (3 / 100) (rangeV L) + block L J (3 / 100) (17 / 100) (rangeV L) +
  block L J (17 / 100) b (rangeV L)

def columnE (L : ℝ) (J : ℕ) : Column := block L J (3 / 100) (17 / 100) (rangeE L)

def columnsAt (L : ℝ) (J : ℕ) : Columns where
  A := whole (rangeV L b) L
  V := columnV L J
  E := columnE L J
  W := whole (shellSet (cutoff L H) L) L

theorem gridpoint_last {J : ℕ} (hJ : 0 < J) (a r : ℝ) :
    gridpoint a ((r - a) / J) J = r := by
  rw [gridpoint, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hJ.ne')]
  ring

theorem gridpoint_mono {a w : ℝ} (hw : 0 ≤ w) : Monotone (gridpoint a w) :=
  fun i j hij => by unfold gridpoint; gcongr

theorem cost_sum_right {ι : Type} (t : Finset ι) (N : ℕ) (L : ℝ) (f : Column) (g : ι → Column) :
    cost N L f (∑ i ∈ t, g i) = ∑ i ∈ t, cost N L f (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [cost,harm,shift]
  | @insert i t hn ih => rw [sum_insert hn, sum_insert hn, cost.add_right, ih]

theorem block_bound {L a r t : ℝ} {J : ℕ} (hL : 10 ^ 9 ≤ L) (hJ : 0 < J)
    (ha : 0 ≤ a) (har : a ≤ r) (hr : r ≤ b) (K : ℝ → Finset ℕ)
    (hm : ∀ y ∈ Set.Icc a r, K y ⊆ Icc 1 (cutoff L H) ∧ t * y - 37 / L ≤ massSum (K y) L) :
    cost (cutoff L β) L unitCol (block L J a r K) ≤
      -t * (r ^ 2 - a ^ 2) / 2 + t * (r - a) ^ 2 / (2 * J) + J * (49 / L) := by
  let w := (r - a) / J
  let x := gridpoint a w
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr har) (Nat.cast_nonneg _)
  have hx : Monotone x := gridpoint_mono hw
  have h0 : x 0 = a := by simp [x, gridpoint]
  have hlast : x J = r := gridpoint_last hJ a r
  let F := fun i => t * (x i) ^ 2 / 2
  rw [block, cost_sum_right]
  calc
    _ ≤ ∑ i ∈ range J, (-(F (i + 1) - F i) + (t * w ^ 2 / 2 + 49 / L)) := by
      refine sum_le_sum fun i hi => ?_
      have he : x i ≤ x (i + 1) := hx (Nat.le_succ i)
      have h1 : a ≤ x i := h0 ▸ hx (Nat.zero_le i)
      have h2 : x (i + 1) ≤ r := (hx (mem_range.mp hi)).trans_eq hlast
      obtain ⟨hs,hk⟩ := hm _ ⟨h1, he.trans h2⟩
      refine (cell_bound hL (ha.trans h1) he (h2.trans hr) hs hk).trans_eq ?_
      have hstep : x (i + 1) = x i + w := by simp [x,gridpoint]; ring
      unfold F
      rw [hstep]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_neg_distrib, sum_range_sub, sum_const, nsmul_eq_mul, card_range]
      unfold F
      rw [h0,hlast]
      unfold w
      have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
      field_simp
      ring

end PrimeGaps
