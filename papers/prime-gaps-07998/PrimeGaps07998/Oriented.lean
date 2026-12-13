import PrimeGaps07998.WindowFirst
import PrimeGaps07998.ChangeMeasure

/-! Reindex the oriented shift over actual integer multipliers. The
target cutoff stays at N, including when the source is divisible by p. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical
open scoped ArithmeticFunction

variable {N K p j : ℕ} {L l r u v : ℝ} {f g : Column}

def orient (N q : ℕ) (a b : Column) := harm (N/q) a (run q b)

theorem shift_rows (N : ℕ) (L : ℝ) (a b : Column) :
    shift N L a b = ∑ q ∈ ids N, linkWeight L q * orient N q a b := by
  let F := fun n q : ℕ => Λ q / L * a (n/q) * b n / (n:ℝ)
  have hn : ∀ n ∈ ids N, n.divisors = (ids N).filter (· ∣ n) := by
    intro n hn
    ext q
    exact ⟨fun h => mem_filter.mpr ⟨covers_Icc N _ hn h,Nat.dvd_of_mem_divisors h⟩,
      fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,(Nat.ne_of_gt (mem_Icc.mp hn).1)⟩⟩
  calc
    _ = ∑ n ∈ ids N, ∑ q ∈ ids N, if q ∣ n then F n q else 0 := by
      refine sum_congr rfl fun n h => ?_
      rw [← sum_filter,← hn _ h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      have hp := (mem_Icc.mp hq).1
      rw [← sum_filter,ids,sum_multiples_div hp,orient,harm,mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp only [linkWeight,F,run,Nat.mul_div_cancel _ hp,Nat.cast_mul]
      rw [div_mul_eq_div_div]
      ring

theorem orient_power (hl : 0 < L) (hp : p.Prime) (hj : j ≠ 0)
    (N K : ℕ) (l r u v : ℝ) (f g : Column) :
    let z := scale L (p^j)
    let a := max l (u-z)
    let b := min r (v-z)
    orient N (p^j) (win L l r (R K L f)) (win L u v (R K L g)) =
      harm (N/p^j) (R K L f) (win L a b (R K L g)) -
      harm (N/p^j) (R K L f) (win L a b (R K L (jump K p g))) := by
  rw [orient,run_win hl (pow_pos hp.pos j),run_R hp hj,
    harm_double hl,win_sub,harm_diff]

theorem orient_abs (hL : 100 ≤ L) (hN : N ≤ cutoff L 1) (hK : K ≤ N)
    (hf : Small K f) (hg : Small K g) (hp : p.Prime) (hj : j ≠ 0)
    (l r u v : ℝ) :
    |orient N (p^j) (win L l r (R K L f)) (win L u v (R K L g))| ≤ 20 := by
  rw [orient_power (by linarith : 0 < L) hp hj]
  have ht (h : Column) (hh : Small K h) (x y : ℝ) :
      |harm (N/p^j) (R K L f) (win L x y (R K L h))| ≤ 10 :=
    (abs_sum_le_sum_abs _ _).trans (win_bound hL ((Nat.div_le_self _ _).trans hN)
      (hK.trans hN) hf hh x y)
  exact (abs_sub _ _).trans ((add_le_add (ht g hg _ _) (ht _ (small_jump hp.pos hg) _ _)).trans
    (by norm_num))

theorem orient_high (hl : 0 < L) (hw : GoodWindow l r) (hp : cutoff L H < p)
    (a u : Column) :
    orient (cutoff L β) p (win L l r a) u = 0 := by
  have h0 : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp
  have hz : H < scale L p := lt_of_not_ge fun h => hp.not_ge ((le_cutoff hl h0).mpr h)
  rw [orient,cutoff_div hl β h0]
  refine sum_eq_zero fun d hd => ?_
  have ht := rangeV_scale hl hd
  have hm : d ∉ band L l r := fun h => by
    linarith only [ht,hz,((mem_band hl).mp h).2.1,hw.left,show β-H ≤ c by norm_num [β,H,c]]
  simp [win,hm]

end PrimeGaps.Pair
