import PrimeGaps07998.ThinTest

/-! One common finite prefix at the upper edge of the support represents
all the shorter prefixes. Each atom carries Λ with all its prime powers. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Filter MeasureTheory Finset Wings
open scoped ArithmeticFunction

def cap (a x : ℝ) (r : ℕ) (v : ℝ) := Icc 1 ⌊start a x v / r⌋₊

def countAt (a x : ℝ) (r : ℕ) (v : ℝ) := ∑ n ∈ cap a x r v, Λ n

def response (w : ℝ → ℝ) (a x : ℝ) (r : ℕ) :=
  ∑ n ∈ cap a x r 6, Λ n * thin w (bandwidth a x) (coord a x (r*n))

theorem cap_iff {a x u : ℝ} (hx : 0 < x) (ht : 0 < bandwidth a x) {r n : ℕ}
    (hr : 0 < r) (hn : 0 < n) :
    n ∈ cap a x r u ↔ coord a x (r*n) ≤ u := by
  have hy : 0 < start a x u := mul_pos hx (Real.exp_pos _)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [cap,mem_Icc,and_iff_right (show 1 ≤ n from hn), Nat.le_floor_iff (by positivity),
    le_div_iff₀ hr',mul_comm,← Nat.cast_mul,
    ← Real.log_le_log_iff (by positivity) hy,start_log hx,
    ← sub_le_iff_le_add',le_div_iff₀ ht,coord]
  constructor <;> intro h <;> linarith

theorem cap_filter {a x u : ℝ} (hx : 0 < x) (ht : 0 < bandwidth a x) {r : ℕ}
    (hr : 0 < r) (hu : u ≤ 6) :
    cap a x r u = (cap a x r 6).filter fun n => coord a x (r*n) ≤ u := by
  ext n
  rw [mem_filter]
  by_cases hn : 0 < n
  · rw [cap_iff hx ht hr hn,cap_iff hx ht hr hn]
    exact ⟨fun h => ⟨h.trans hu,h⟩,fun h => h.2⟩
  · simp [cap,show n=0 by omega]

def atomAt (w : ℝ → ℝ) (a x : ℝ) (r n : ℕ) (u : ℝ) :=
  Λ n * (Set.Ici (coord a x (r*n))).indicator (slope w (bandwidth a x)) u

theorem atom_sum (w : ℝ → ℝ) {a x : ℝ} (hx : 0 < x) (ht : 0 < bandwidth a x) {r : ℕ}
    (hr : 0 < r) :
    (fun u => slope w (bandwidth a x) u * countAt a x r u) =ᵐ[volume.restrict strip]
      (fun u => ∑ n ∈ cap a x r 6, atomAt w a x r n u) := by
  filter_upwards [ae_restrict_mem (show MeasurableSet strip from measurableSet_Ioc)] with u hu
  rw [countAt,cap_filter hx ht hr hu.2,Finset.sum_filter,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : coord a x (r*n) ≤ u <;> simp [atomAt,Set.indicator,h,mul_comm]

theorem atom_int {w : ℝ → ℝ} (hw : RegularTest w) (a x : ℝ) (r n : ℕ) :
    IntegrableOn (atomAt w a x r n) strip :=
  ((slope_int hw _).indicator measurableSet_Ici).const_mul _

theorem count_int {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ} (hx : 0 < x)
    (ht : 0 < bandwidth a x) {r : ℕ} (hr : 0 < r) :
    IntegrableOn (fun u => slope w (bandwidth a x) u * countAt a x r u) strip :=
  (integrable_finsetSum _ (fun n _ => atom_int hw a x r n)).congr (atom_sum w hx ht hr).symm

theorem count_integral {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ} (hx : 0 < x)
    (ht : 0 < bandwidth a x) {r : ℕ} (hr : 0 < r) :
    (∫ u in strip, slope w (bandwidth a x) u * countAt a x r u) = -response w a x r := by
  rw [integral_congr_ae (atom_sum w hx ht hr),integral_finsetSum _ (fun n _ => atom_int hw a x r n),
    response,← sum_neg_distrib]
  refine sum_congr rfl fun n hn => ?_
  unfold atomAt
  rw [integral_const_mul,slope_step hw,mul_neg]

end PrimeGaps.Sharp
