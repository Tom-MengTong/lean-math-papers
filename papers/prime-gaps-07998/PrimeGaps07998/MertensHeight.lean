import PrimeGaps07998.LaplaceGap

/-! A finite upper bound for the product V and a scale for each prime.
Heights need not approximate log p for small p. The cost of all such
exceptions is bounded independently of the sieve level. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Height
open Finset Real Radical LocalMass

def v : ℝ := 9/16
theorem v_pos : 0 < v := by norm_num [v]

def threshold := max 40 (400*budget)
def V (N : ℕ) := (Z (small N))⁻¹
def cost (p : ℕ) := v * Z (small (p-1))
def level (P : Finset ℕ) := ∑ p ∈ P, cost p
def overhead := logSum ⌊exp threshold⌋₊

theorem V_pos (N : ℕ) : 0 < V N := inv_pos.mpr (Z_pos (primes _))
theorem cost_pos (p : ℕ) : 0 < cost p := mul_pos v_pos (Z_pos (primes _))
theorem level_nn (P : Finset ℕ) : 0 ≤ level P := sum_nonneg fun p _ => (cost_pos p).le
theorem overhead_nn : 0 ≤ overhead := by
  unfold overhead logSum
  exact sum_nonneg fun p _ => log_natCast_nonneg p

theorem Z_lower {N : ℕ} (h : threshold ≤ log (N+1:ℝ)) :
    log (N+1:ℝ) ≤ v * Z (small N) := by
  set L := log (N+1:ℝ)
  obtain ⟨hl,hb⟩ := max_le_iff.mp h
  have hp : 0 < L := by linarith
  have hh := (damp_lower hp (show L = log (N+1:ℝ) from rfl)).trans (damp_upper N hp)
  have hd : (14.23:ℝ) ≤ exp (decay L (small N)) :=
    exp_fraction.le.trans (exp_le_exp.mpr (decay_level hl rfl hb))
  rw [exp_neg (decay L (small N)),← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hh
  have hn : 1-(1:ℝ)/2500 ≤ 1-exp (-8) := by
    rw [exp_neg,one_div]
    exact sub_le_sub_left (inv_anti₀ (by norm_num) exp_eight.1.le) _
  have hm := (mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ L/8))
    hd (by norm_num) (mul_nonneg (by positivity) (by linarith only [hn]))).trans hh
  unfold v
  linarith only [hm,hp]

theorem mertens_upper {N : ℕ} (h : threshold ≤ log (N+1:ℝ)) :
    V N * log (N+1:ℝ) ≤ 9/16 := by
  rw [V,inv_mul_le_iff₀ (Z_pos (primes _)),mul_comm]
  exact Z_lower h

theorem log_le_cost {p : ℕ} (hp : 1 ≤ p) (hl : threshold ≤ log p) :
    log p ≤ cost p := by
  have he : (↑(p-1):ℝ)+1 = p := by rw [Nat.cast_sub hp,Nat.cast_one,sub_add_cancel]
  rw [← he] at hl ⊢
  exact Z_lower hl

theorem log_le_level {P : Finset ℕ} (hp : AllPrime P) :
    log (value P) ≤ level P + overhead := by
  have hh : ∀ p ∈ P, (p:ℝ) ≠ 0 := fun p hm => by exact_mod_cast (hp p hm).ne_zero
  rw [value,Nat.cast_prod,log_prod hh,level,← sub_le_iff_le_add',← sum_sub_distrib]
  let S := P.filter (fun p : ℕ => log p < threshold)
  have hS : S ⊆ Icc 1 ⌊exp threshold⌋₊ := by
    intro p hm
    obtain ⟨hm,hl⟩ := mem_filter.mp hm
    have h := hp p hm
    have hn : 0 < (p:ℝ) := by exact_mod_cast h.pos
    exact mem_Icc.mpr ⟨h.one_le,Nat.le_floor ((log_le_iff_le_exp hn).mp hl.le)⟩
  unfold overhead logSum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => log p) hS
    (fun p _ _ => log_natCast_nonneg p))
  unfold S
  rw [sum_filter]
  refine sum_le_sum fun p hm => ?_
  split
  · exact sub_le_self _ (cost_pos p).le
  next h => exact sub_nonpos.mpr (log_le_cost (hp p hm).one_le (le_of_not_gt h))

end PrimeGaps.Height
