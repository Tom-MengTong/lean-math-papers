import PrimeGaps07998.RightWeil
import PrimeGaps07998.ColumnEnergy

/-! The entire translated geometric tail costs at most
2 N ‖k‖₁ times the harmonic energy. No pointwise growth bound for a
and no uniformity in the number of mesh points is used. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.PositiveSide
open MeasureTheory Filter Complex Finset

theorem L1_nonneg (k : ℝ → ℂ) : 0 ≤ L1 k := integral_nonneg fun _ => norm_nonneg _

theorem L1_shift (k : ℝ → ℂ) (q : ℝ) : L1 (translate k q) = L1 k :=
  integral_add_right_eq_self (fun u => ‖k u‖) q

theorem L1_scale (k : ℝ → ℂ) {T : ℝ} (ht : 0 < T) :
    L1 (dilate k T) = L1 k / T := by
  have h := Measure.integral_comp_mul_left (fun t => ‖k t‖) T
  rw [abs_of_pos (inv_pos.mpr ht),smul_eq_mul,← div_eq_inv_mul] at h
  exact h

theorem coarse_tail {k : ℝ → ℂ} (hk : Test k) (hr : Away k 1) :
    ‖tail k‖ ≤ L1 k * 2 := by
  refine (tail_bound hk le_rfl hr).trans (mul_le_mul_of_nonneg_left ?_ (L1_nonneg k))
  exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by norm_num))

theorem amp_energy (N : ℕ) (a : Column) :
    (∑ d ∈ Icc 1 N, ‖amp a d‖)^2 ≤ N * harm N a a := by
  have h := sum_mul_sq_le_sq_mul_sq (Icc 1 N) (fun _ => (1:ℝ)) (fun d => ‖amp a d‖)
  have hn (d : ℕ) : ‖amp a d‖^2 = a d * a d / d := by
    rw [amp,norm_real,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (by positivity),sq]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hn,harm,
    Nat.card_Icc,Nat.add_sub_cancel] using h

theorem pair_norm_bound {N : ℕ} (a : Column) (F : ℕ → ℕ → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ d ∈ Icc 1 N, ∀ e ∈ Icc 1 N, ‖F d e‖ ≤ B) :
    ‖pairTerms N a F‖ ≤ N * harm N a a * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (amp_energy N a) hb)
  rw [pairTerms,sq,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hf d hd e he) (by positivity)

def floorLog (N : ℕ) := 1 + 2 * Real.log N

theorem shift_away {k : ℝ → ℂ} {N d e : ℕ} (hr : Away k (floorLog N))
    (hd : d ∈ Icc 1 N) (he : e ∈ Icc 1 N) :
    Away (translate k (Real.log d + Real.log e)) 1 := by
  intro u hu
  have hh (i : ℕ) (hi : i ∈ Icc 1 N) : Real.log i ≤ Real.log N := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    apply Real.log_le_log
    · exact_mod_cast (show 0 < i by omega)
    · exact_mod_cast h2
  apply hr
  unfold floorLog
  linarith [hh d hd,hh e he]

def physical (k : ℝ → ℂ) := mainTerm k - primeSum k
def double (N : ℕ) (a : Column) (k : ℝ → ℂ) :=
  pairTerms N a fun d e => physical (translate k (Real.log d + Real.log e))

theorem physical_error {k : ℝ → ℂ} {N : ℕ} (hk : Test k) (hr : Away k (floorLog N))
    (hc : GammaControl) (hs : GammaSeries) (a : Column) :
    ‖shiftedRHS N a 1 k - double N a k‖ ≤ N * harm N a a * (L1 k * 2) := by
  let F := fun d e : ℕ => -tail (translate k (Real.log d + Real.log e))
  have hh : shiftedRHS N a 1 k - double N a k = pairTerms N a F := by
    simp only [shiftedRHS,one_mul,double,pairTerms,← sum_sub_distrib]
    refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
    rw [formula (hk.shift _) le_rfl (shift_away hr hd he) hc hs]
    unfold F physical
    ring
  rw [hh]
  refine pair_norm_bound a F (mul_nonneg (L1_nonneg _) (by norm_num)) (fun d hd e he => ?_)
  unfold F
  rw [norm_neg]
  exact (coarse_tail (hk.shift _) (shift_away hr hd he)).trans_eq (by rw [L1_shift])

end PrimeGaps.PositiveSide
