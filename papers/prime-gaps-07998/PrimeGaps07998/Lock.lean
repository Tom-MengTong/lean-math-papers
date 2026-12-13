import PrimeGaps07998.Transfer

/-! When the Fourier-side support lies strictly within 1/(N+1), a
positive integer product md must equal e. The larger integer need not
be bounded by N. The opposite orientation gives me=d and uses the
same test at zero, with no implicit restriction to first prime powers. -/
noncomputable section
open Finset
open scoped ArithmeticFunction
namespace PrimeGaps

def Narrow (N : ℕ) (k : ℝ → ℂ) : Prop := ∀ u, 1 / ((N : ℝ) + 1) ≤ |u| → k u = 0

theorem log_separation {N d e : ℕ} (hd : 0 < d) (hn : d ≤ N) (he : d < e) :
    1 / ((N : ℝ) + 1) ≤ Real.log e - Real.log d := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (d : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast Nat.succ_le_of_lt he
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d / ((d : ℝ) + 1) by positivity)
  rw [Real.log_div h.ne' (by positivity), show (d : ℝ) / (d + 1) - 1 =
    -(1 / (d + 1)) by field_simp; ring] at hl
  calc
    _ ≤ 1 / ((d : ℝ) + 1) := by gcongr
    _ ≤ _ := by linarith [Real.log_le_log (by positivity) hd']

theorem Narrow.lock {N d e : ℕ} {k : ℝ → ℂ} (hk : Narrow N k) (hd : 0 < d) (he : 0 < e)
    (hsmall : d ≤ N ∨ e ≤ N) :
    k (Real.log d - Real.log e) = if d = e then k 0 else 0 := by
  rcases lt_trichotomy d e with h | rfl | h
  · rw [ite_eq_right h.ne]
    apply hk
    exact (log_separation hd (by omega) h).trans (by
      rw [← abs_sub_comm]; exact le_abs_self _)
  · simp
  · rw [ite_eq_right h.ne']
    exact hk _ ((log_separation he (by omega) h).trans (le_abs_self _))

def dirPrime (k : ℝ → ℂ) (d e : ℕ) : ℂ :=
  if d ∣ e then ((Λ (e / d) / Real.sqrt ↑(e / d : ℕ) : ℝ) : ℂ) * k 0 else 0

def shiftLog (d e : ℕ) := Real.log d - Real.log e

def primePair (k : ℝ → ℂ) (d e : ℕ) : ℂ :=
  ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) *
    (translate k (shiftLog d e) (Real.log n) + translate k (shiftLog d e) (-Real.log n))

theorem oriented_hasSum (k : ℝ → ℂ) {d e : ℕ} (hd : 0 < d) :
    HasSum (fun n : ℕ => ((Λ n / Real.sqrt n : ℝ) : ℂ) *
      (if n * d = e then k 0 else 0)) (dirPrime k d e) := by
  rw [dirPrime]
  by_cases h : d ∣ e
  · rw [ite_eq_left h]
    refine (hasSum_ite_eq (e / d) _).congr_fun ?_
    intro n
    by_cases hn : n = e / d
    · simp [hn, Nat.div_mul_cancel h]
    · have hne : n * d ≠ e := fun eq => hn (Nat.div_eq_of_eq_mul_left hd eq.symm).symm
      simp [hn,hne]
  · rw [ite_eq_right h]
    apply hasSum_zero.congr_fun
    intro n
    have hne : n * d ≠ e := fun eq => h (eq ▸ dvd_mul_left d n)
    simp [hne]

theorem Narrow.primePair {N d e : ℕ} {k : ℝ → ℂ} (hk : Narrow N k)
    (hd : d ∈ Icc 1 N) (he : e ∈ Icc 1 N) :
    PrimeGaps.primePair k d e = dirPrime k d e + dirPrime k e d := by
  obtain ⟨hd,hD⟩ := mem_Icc.mp hd
  obtain ⟨he,hE⟩ := mem_Icc.mp he
  apply HasSum.tsum_eq
  apply ((oriented_hasSum k hd).add (oriented_hasSum k he)).congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hlog₁ : Real.log n + shiftLog d e = Real.log ↑(n * d) - Real.log e := by
    rw [shiftLog, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  have hlog₂ : -Real.log n + shiftLog d e = Real.log d - Real.log ↑(n * e) := by
    rw [shiftLog, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  simp only [translate,hlog₁,hlog₂,hk.lock (Nat.mul_pos hn0 hd) he (Or.inr hE),
    hk.lock hd (Nat.mul_pos hn0 he) (Or.inl hD), eq_comm (a := d) (b := n * e),mul_add]

theorem Narrow.diagonal {N : ℕ} {k : ℝ → ℂ} (hk : Narrow N k) (a : Column) :
    pairTerms N a (fun d e => k (shiftLog d e)) = (harm N a a : ℂ) * k 0 := by
  rw [pairTerms,harm,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_eq_single_of_mem d hd]
  · simp only [shiftLog,sub_self,amp,← Complex.ofReal_mul]
    rw [div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · intro e he hne
    rw [shiftLog, hk.lock (mem_Icc.mp hd).1 (mem_Icc.mp he).1 (Or.inl (mem_Icc.mp hd).2),
      ite_eq_right hne.symm, mul_zero]

theorem scale_identity {m d e : ℕ} (h : m * d = e) :
    Real.sqrt d * Real.sqrt e * Real.sqrt m = (e : ℝ) := by
  rw [mul_right_comm, ← Real.sqrt_mul (Nat.cast_nonneg d), mul_comm (d : ℝ),
    ← Nat.cast_mul, h, Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem dirPrime_weight {d e : ℕ} {L : ℝ} (hL : 0 < L) (hd : d ∣ e)
    (a : Column) (k : ℝ → ℂ) :
    amp a d * amp a e * dirPrime k d e =
      ((L * (Λ (e / d) / L * a d * a e / e) : ℝ) : ℂ) * k 0 := by
  rw [dirPrime,ite_eq_left hd,← mul_assoc,amp,amp,← Complex.ofReal_mul,← Complex.ofReal_mul,
    div_mul_div_comm,div_mul_div_comm,scale_identity (Nat.div_mul_cancel hd)]
  congr 2
  rw [← mul_div_assoc,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hL.ne']
  ring

theorem dirPrime_sum (N : ℕ) {L : ℝ} (hL : 0 < L) (a : Column) (k : ℝ → ℂ) :
    pairTerms N a (dirPrime k) = ((L * shift N L a a : ℝ) : ℂ) * k 0 := by
  rw [pairTerms, sum_comm, shift, mul_sum, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun e he => ?_
  have hei := mem_Icc.mp he
  have hsub : e.divisors ⊆ Icc 1 N := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.divisor_le hd).trans hei.2⟩
  rw [← sum_subset hsub (f := fun d => amp a d * amp a e * dirPrime k d e)
      (fun d _ h => by
        have hnd : ¬d ∣ e := fun hd => h (Nat.mem_divisors.mpr ⟨hd,Nat.ne_of_gt hei.1⟩)
        simp [dirPrime,hnd]),
      ← Nat.sum_div_divisors e (fun d => amp a d * amp a e * dirPrime k d e),
      mul_sum,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun q hq => ?_
  have hd := Nat.dvd_of_mem_divisors hq
  rw [dirPrime_weight hL (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd (Nat.ne_of_gt hei.1)]

theorem Narrow.prime_total {N : ℕ} {L : ℝ} {k : ℝ → ℂ} (hk : Narrow N k)
    (hL : 0 < L) (a : Column) :
    pairTerms N a (PrimeGaps.primePair k) = ↑(2 * L * shift N L a a : ℝ) * k 0 := by
  have he : pairTerms N a (PrimeGaps.primePair k) =
      pairTerms N a (dirPrime k) + pairTerms N a (dirPrime k) := by
    unfold pairTerms
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    rw [hk.primePair hd he, mul_add, mul_comm (amp a e) (amp a d)]
  rw [he,dirPrime_sum N hL]
  push_cast
  ring

end PrimeGaps
