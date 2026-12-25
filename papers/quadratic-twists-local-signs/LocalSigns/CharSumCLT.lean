import LocalSigns.Interfaces3
import LocalSigns.MeanSquare

/-!
# Central limit theorem for `∑_p v_p χ_D(p)` under the auxiliary weights (round 3a)

Proved here: `charSumCLT : CharSumCLT` (`Interfaces3.lean`), the central limit theorem behind
"To justify the Gaussian limit…" in the proof of Proposition 5.1 of the paper.

Route: the moment method of the manuscript, with two changes. The main terms of the moments
are not computed by pairings: they are identified exactly with the moments of a Rademacher
model. Gaussian moment determinacy (not in mathlib) is replaced by characteristic functions and
Lévy's continuity theorem.

* **Model.** `T = ∑_q a_q ε_q` with independent uniform signs `ε_q`, realized as the average
  `mE` over `Fin N → Bool`. Its `k`-th moment is the sum over tuples `g` of `∏ a_{g_i}` times
  the indicator that every entry of `g` occurs an even number of times (`mE_pow_T`); its
  characteristic function is `∏_q cos(t a_q)` (`mE_cexp`); its even moments satisfy
  `E T^{2m} ≤ 2 (2m)! λ^{-2m} exp(λ² ∑ a²/2)` (`mE_pow_le`, from `cosh x ≤ exp(x²/2)`).
* **Moments** (`moment_diff_le`, `tendsto_momDiff`). Expand `E_w S^k` by complete
  multiplicativity (`kronecker_prod`). Tuples whose product is not a square contribute at most
  `|C₀| N^k L X^{-9/10} (∑_q |a_q|)^k ≤ 2·4^k |C₀| L X^{-2/5}`, by the first bound of (4.1) and
  `Y^{2k} ≤ X^{1/2}`. For the other tuples `|E_w ∏_i χ_D(g_i) - 1| ≤ ∑_j P(g_j ∣ D)`; summed,
  this is `∑_j E[T_{|a|}^{k-1} T_{|a| h}]` with `h_q = P(q ∣ D)`, at most
  `k (E T_{|a|}^{2k-2})^{1/2} (∑_q a_q² h_q²)^{1/2}` by Cauchy–Schwarz in the model. By the
  second bound of (4.1), `∑_q a_q² h_q² ≤ ∑_p v_p²/p + C₀ L X^{-9/10} ∑_p v_p²`, and
  `∑_p v_p²/p → 0` by splitting at a fixed prime and `max |v_p| → 0` (`tendsto_sum_sq_div`).
  So `E_w S^k - E T^k → 0` for every fixed `k`.
* **Characteristic functions** (`charfun_diff_le`, `tendsto_wcharfun`). By
  `|e^{ix} - ∑_{k<n} (ix)^k/k!| ≤ |x|^n/n!` (`norm_cexp_sub_sum_le`) at even order `n = 2m`,
  `|E_w e^{itS} - ∏_q cos(t a_q)| ≤ ∑_{k ≤ 2m} |t|^k/k! |E_w S^k - E T^k| +
  4 (|t|/λ)^{2m} exp(λ² ∑ a²/2)`; take `λ = 2|t| + 1`, then `m` large, then `X` large.
  Finally `∏_q cos(t a_q) → exp(-σ² t²/2)`, since `|cos x - exp(-x²/2)| ≤ x⁴` for `|x| ≤ 1`
  and `∑ a_q⁴ ≤ max a² ∑ a²` (`tendsto_prod_cos`).
* **Conclusion.** Under (4.1) the characteristic function of the law of `S` under `auxProb` is
  the finite sum `∑_D w_D e^{itS(D)}` (`charFun_map_auxProb`). Lévy's continuity theorem
  (`ProbabilityMeasure.tendsto_of_tendsto_charFun`, for sequences) and the sequential
  characterization of limits along `atTop` on `ℝ` give `TendstoInDistribution`. The case
  `σ = 0` needs no separate treatment.

About the weights only `w ≥ 0`, `∑ w = 1` and the two bounds of (4.1) are used, with
`χ_D(p) = 0` for `p ∣ D` and `χ_D(p)² = 1` otherwise (`kronecker_prime_of_dvd`,
`kronecker_prime_sq`). Helper declarations are in the namespace `LocalSigns.CharSumCLT`.
-/

namespace LocalSigns

namespace CharSumCLT

open Complex Filter Topology Finset MeasureTheory ProbabilityTheory Classical
open scoped Nat

noncomputable section

/-! ## Taylor's bound for `e^{ix}` -/

/-- The derivative of the partial sums of `e^{is}`. -/
lemma hasDerivAt_expPartial (n : ℕ) (x : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ k ∈ range (n + 1), ((s : ℂ) * I) ^ k / (k ! : ℂ))
      (I * ∑ k ∈ range n, ((x : ℂ) * I) ^ k / (k ! : ℂ)) x := by
  have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).mul_const I
  have hk : ∀ k ∈ range (n + 1), HasDerivAt (fun s : ℝ => ((s : ℂ) * I) ^ k / (k ! : ℂ))
      ((k : ℂ) * ((x : ℂ) * I) ^ (k - 1) * I / (k ! : ℂ)) x := by
    intro k _
    exact (hlin.pow k).div_const _
  have hsum := HasDerivAt.fun_sum hk
  convert hsum using 1
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast
  field_simp

/-- Taylor's bound for `e^{ix}`, `x` real: `|e^{ix} - ∑_{k<n} (ix)^k/k!| ≤ |x|^n/n!`. -/
lemma norm_cexp_sub_sum_le (n : ℕ) (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * I) - ∑ k ∈ range n, ((x : ℂ) * I) ^ k / (k ! : ℂ)‖ ≤
      |x| ^ n / (n ! : ℝ) := by
  induction n generalizing x with
  | zero => simp [Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    have key : ∀ y : ℝ, 0 ≤ y →
        ‖Complex.exp ((y : ℂ) * I) - ∑ k ∈ range (n + 1), ((y : ℂ) * I) ^ k / (k ! : ℂ)‖ ≤
          y ^ (n + 1) / ((n + 1) ! : ℝ) := by
      intro y hy
      have hderiv : ∀ s : ℝ, HasDerivAt
          (fun s : ℝ => Complex.exp ((s : ℂ) * I) -
            ∑ k ∈ range (n + 1), ((s : ℂ) * I) ^ k / (k ! : ℂ))
          (I * (Complex.exp ((s : ℂ) * I) - ∑ k ∈ range n, ((s : ℂ) * I) ^ k / (k ! : ℂ))) s := by
        intro s
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).mul_const I
        have := (hlin.cexp).sub (hasDerivAt_expPartial n s)
        convert this using 1
        ring
      have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ (n + 1) / ((n + 1) ! : ℝ))
          (s ^ n / (n ! : ℝ)) s := by
        intro s
        have := (hasDerivAt_pow (n + 1) s).div_const ((n + 1) ! : ℝ)
        convert this using 1
        rw [Nat.factorial_succ]
        have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        push_cast
        field_simp
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
        (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ => (hderiv s).hasDerivWithinAt) ?_ hB ?_ ⟨hy, le_refl y⟩
      · simp [Finset.sum_range_succ']
      · intro s hs
        rw [norm_mul, Complex.norm_I, one_mul]
        have := ih s
        rwa [abs_of_nonneg hs.1] at this
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact key x hx
    · have h := key (-x) (by linarith)
      rw [abs_of_nonpos hx]
      have hconj : (starRingEnd ℂ) (Complex.exp (((-x : ℝ) : ℂ) * I) -
          ∑ k ∈ range (n + 1), ((((-x : ℝ) : ℂ)) * I) ^ k / (k ! : ℂ)) =
          Complex.exp ((x : ℂ) * I) - ∑ k ∈ range (n + 1), ((x : ℂ) * I) ^ k / (k ! : ℂ) := by
        rw [map_sub, ← Complex.exp_conj, map_sum]
        congr 1
        · congr 1
          simp [Complex.conj_ofReal]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_div₀, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
          congr 2
          push_cast
          ring
      rw [← hconj, Complex.norm_conj]
      exact h


/-! ## The Rademacher model -/

/-- `±1` from a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The product formula for sums over sign vectors. -/
lemma sum_prod_bool {R : Type*} [CommSemiring R] (N : ℕ) (f : Fin N → Bool → R) :
    ∑ ω : Fin N → Bool, ∏ q : Fin N, f q (ω q) = ∏ q : Fin N, (f q true + f q false) := by
  rw [← Fintype.prod_sum]
  simp

/-- The multiplicity of `q` in a tuple `g`. -/
def mult {N k : ℕ} (g : Fin k → Fin N) (q : Fin N) : ℕ := #{i | g i = q}

/-- Every entry of the tuple occurs an even number of times. -/
def EvenMult {N k : ℕ} (g : Fin k → Fin N) : Prop := ∀ q : Fin N, Even (mult g q)

lemma prod_comp_mult {M : Type*} [CommMonoid M] {N k : ℕ} (f : Fin N → M) (g : Fin k → Fin N) :
    ∏ i : Fin k, f (g i) = ∏ q : Fin N, f q ^ mult g q := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := (univ : Finset (Fin k))) (t := univ)
    (g := g) (fun i _ => mem_univ (g i))]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [mult, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

lemma sum_prod_sgn {N k : ℕ} (g : Fin k → Fin N) :
    ∑ ω : Fin N → Bool, ∏ i : Fin k, sgn (ω (g i)) =
      (2 : ℝ) ^ N * if EvenMult g then (1 : ℝ) else 0 := by
  rw [Finset.sum_congr rfl (fun (ω : Fin N → Bool) _ => prod_comp_mult (fun q => sgn (ω q)) g)]
  rw [sum_prod_bool N (fun q b => sgn b ^ mult g q)]
  have h : ∀ q : Fin N, sgn true ^ mult g q + sgn false ^ mult g q =
      2 * if Even (mult g q) then 1 else 0 := by
    intro q
    rcases Nat.even_or_odd (mult g q) with h | h
    · simp [sgn, h, h.neg_one_pow]; norm_num
    · simp [sgn, h.neg_one_pow, Nat.not_even_iff_odd.2 h]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_boole]
  by_cases hE : EvenMult g
  · rw [ite_eq_left (fun i _ => hE i), ite_eq_left hE]
  · rw [ite_eq_right (fun h' => hE fun i => h' i (mem_univ i)), ite_eq_right hE]

/-- The average over sign vectors. -/
def mE (N : ℕ) (F : (Fin N → Bool) → ℝ) : ℝ := ∑ ω : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * F ω

/-- The model sum `∑_q a_q ε_q`. -/
def T (N : ℕ) (a : Fin N → ℝ) (ω : Fin N → Bool) : ℝ := ∑ q : Fin N, a q * sgn (ω q)

lemma mE_prod (N : ℕ) (f : Fin N → Bool → ℝ) :
    mE N (fun ω : Fin N → Bool => ∏ q : Fin N, f q (ω q)) =
      ∏ q : Fin N, (f q true + f q false) / 2 := by
  rw [mE, ← Finset.mul_sum, sum_prod_bool, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

lemma mE_mono (N : ℕ) {F G : (Fin N → Bool) → ℝ} (h : ∀ ω : Fin N → Bool, F ω ≤ G ω) :
    mE N F ≤ mE N G :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (by positivity)

lemma mE_add (N : ℕ) (F G : (Fin N → Bool) → ℝ) :
    mE N (fun ω : Fin N → Bool => F ω + G ω) = mE N F + mE N G := by
  simp only [mE, mul_add, Finset.sum_add_distrib]

lemma mE_const_mul (N : ℕ) (c : ℝ) (F : (Fin N → Bool) → ℝ) :
    mE N (fun ω : Fin N → Bool => c * F ω) = c * mE N F := by
  simp only [mE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- Expanding a product of sums: the general identity used for both the model and the
arithmetic expectations. -/
lemma wsum_prod_sum {α : Type*} {N k : ℕ} (s : Finset α) (μ : α → ℝ) (x : Fin N → α → ℝ)
    (b : Fin k → Fin N → ℝ) :
    ∑ ω ∈ s, μ ω * ∏ i : Fin k, ∑ q : Fin N, b i q * x q ω =
      ∑ g : Fin k → Fin N, (∏ i : Fin k, b i (g i)) * ∑ ω ∈ s, μ ω * ∏ i : Fin k, x (g i) ω := by
  simp_rw [Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun ω _ => ?_
  ring

lemma mE_prod_T {N k : ℕ} (b : Fin k → Fin N → ℝ) :
    mE N (fun ω : Fin N → Bool => ∏ i : Fin k, T N (b i) ω) =
      ∑ g : Fin k → Fin N, (∏ i : Fin k, b i (g i)) * if EvenMult g then (1 : ℝ) else 0 := by
  have := wsum_prod_sum (univ : Finset (Fin N → Bool)) (fun _ => ((2 : ℝ) ^ N)⁻¹)
    (fun q ω => sgn (ω q)) b
  rw [mE]
  simp only [T]
  rw [this]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.mul_sum, sum_prod_sgn]
  field_simp

lemma mE_pow_T {N : ℕ} (k : ℕ) (a : Fin N → ℝ) :
    mE N (fun ω : Fin N → Bool => T N a ω ^ k) =
      ∑ g : Fin k → Fin N, (∏ i : Fin k, a (g i)) * if EvenMult g then (1 : ℝ) else 0 := by
  have := mE_prod_T (k := k) (fun _ => a)
  simpa [Finset.prod_const] using this

lemma mult_two {N : ℕ} (g : Fin 2 → Fin N) (q : Fin N) :
    mult g q = (if g 0 = q then (1 : ℕ) else 0) + (if g 1 = q then (1 : ℕ) else 0) := by
  rw [mult, Finset.card_filter, Fin.sum_univ_two]

lemma evenMult_two_iff {N : ℕ} (g : Fin 2 → Fin N) : EvenMult g ↔ g 0 = g 1 := by
  constructor
  · intro h
    by_contra hne
    have := h (g 0)
    rw [mult_two, ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at this
    exact Nat.not_even_one this
  · intro h q
    rw [mult_two, h]
    split_ifs <;> simp

/-- The second moment of the model: `E(∑ b_q ε_q)² = ∑ b_q²`. -/
lemma mE_sq_T {N : ℕ} (b : Fin N → ℝ) :
    mE N (fun ω : Fin N → Bool => T N b ω ^ 2) = ∑ q : Fin N, b q ^ 2 := by
  rw [mE_pow_T]
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin N) _
    (fun pq : Fin N × Fin N => b pq.1 * b pq.2 * if pq.1 = pq.2 then 1 else 0)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [sq]
  · intro g
    simp only [piFinTwoEquiv_apply, Fin.prod_univ_two]
    congr 1
    by_cases h : g 0 = g 1
    · rw [ite_eq_left ((evenMult_two_iff g).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((evenMult_two_iff g).1 h')), ite_eq_right h]

/-- The moment generating function of the model is at most `exp(λ² ∑ a²/2)`. -/
lemma mE_exp_le {N : ℕ} (a : Fin N → ℝ) (l : ℝ) :
    mE N (fun ω : Fin N → Bool => Real.exp (l * T N a ω)) ≤
      Real.exp (l ^ 2 * (∑ q : Fin N, a q ^ 2) / 2) := by
  have h1 : (fun ω : Fin N → Bool => Real.exp (l * T N a ω)) =
      fun ω => ∏ q : Fin N, (fun (q : Fin N) (b : Bool) => Real.exp (l * a q * sgn b)) q (ω q) := by
    funext ω
    simp only [T, Finset.mul_sum, ← Real.exp_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [h1, mE_prod N (fun (q : Fin N) (b : Bool) => Real.exp (l * a q * sgn b))]
  have h2 : Real.exp (l ^ 2 * (∑ q : Fin N, a q ^ 2) / 2) =
      ∏ q : Fin N, Real.exp ((l * a q) ^ 2 / 2) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [h2]
  refine Finset.prod_le_prod₀ (fun q _ => by positivity) fun q _ => ?_
  have := Real.cosh_le_exp_half_sq (l * a q)
  rw [Real.cosh_eq] at this
  simpa [sgn] using this

/-- Sub-Gaussian bound for the even moments of the model. -/
lemma mE_pow_le {N : ℕ} (a : Fin N → ℝ) (m : ℕ) (l : ℝ) (hl : 0 < l) :
    mE N (fun ω : Fin N → Bool => T N a ω ^ (2 * m)) ≤
      2 * ((2 * m) ! : ℝ) / l ^ (2 * m) * Real.exp (l ^ 2 * (∑ q : Fin N, a q ^ 2) / 2) := by
  have hpt : ∀ ω : Fin N → Bool, T N a ω ^ (2 * m) ≤
      ((2 * m) ! : ℝ) / l ^ (2 * m) * (Real.exp (l * T N a ω) + Real.exp ((-l) * T N a ω)) := by
    intro ω
    have hf : (0 : ℝ) < ((2 * m) ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hlp : 0 < l ^ (2 * m) := pow_pos hl _
    have h1 := Real.pow_div_factorial_le_exp (l * |T N a ω|) (by positivity) (2 * m)
    have h2 : Real.exp (l * |T N a ω|) ≤ Real.exp (l * T N a ω) + Real.exp ((-l) * T N a ω) := by
      rcases le_total 0 (T N a ω) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-l) * T N a ω)]
      · rw [abs_of_nonpos h]
        have : l * -T N a ω = (-l) * T N a ω := by ring
        rw [this]; linarith [Real.exp_pos (l * T N a ω)]
    rw [mul_pow, (even_two_mul m).pow_abs] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hlp]
    rw [div_le_iff₀ hf] at h1
    nlinarith
  calc mE N (fun ω : Fin N → Bool => T N a ω ^ (2 * m))
      ≤ mE N (fun ω : Fin N → Bool => ((2 * m) ! : ℝ) / l ^ (2 * m) *
          (Real.exp (l * T N a ω) + Real.exp ((-l) * T N a ω))) := mE_mono N hpt
    _ = ((2 * m) ! : ℝ) / l ^ (2 * m) * (mE N (fun ω : Fin N → Bool => Real.exp (l * T N a ω)) +
          mE N (fun ω : Fin N → Bool => Real.exp ((-l) * T N a ω))) := by
        rw [mE_const_mul, mE_add]
    _ ≤ ((2 * m) ! : ℝ) / l ^ (2 * m) * (Real.exp (l ^ 2 * (∑ q : Fin N, a q ^ 2) / 2) +
          Real.exp ((-l) ^ 2 * (∑ q : Fin N, a q ^ 2) / 2)) := by
        gcongr
        · exact mE_exp_le a l
        · exact mE_exp_le a (-l)
    _ = 2 * ((2 * m) ! : ℝ) / l ^ (2 * m) * Real.exp (l ^ 2 * (∑ q : Fin N, a q ^ 2) / 2) := by
        rw [neg_sq]; ring

/-- Cauchy–Schwarz for the model average. -/
lemma abs_mE_mul_le {N : ℕ} (F G : (Fin N → Bool) → ℝ) :
    |mE N (fun ω : Fin N → Bool => F ω * G ω)| ≤
      Real.sqrt (mE N (fun ω : Fin N → Bool => F ω ^ 2)) *
        Real.sqrt (mE N (fun ω : Fin N → Bool => G ω ^ 2)) := by
  set c : ℝ := ((2 : ℝ) ^ N)⁻¹ with hc_def
  have hc : 0 ≤ c := by positivity
  have h0 : 0 ≤ mE N (fun ω : Fin N → Bool => F ω ^ 2) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg hc (sq_nonneg _)
  rw [← Real.sqrt_mul h0]
  apply Real.abs_le_sqrt
  have hs : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N → Bool))
    (fun ω => Real.sqrt c * F ω) (fun ω => Real.sqrt c * G ω)
  have e1 : ∀ ω : Fin N → Bool, Real.sqrt c * F ω * (Real.sqrt c * G ω) = c * (F ω * G ω) :=
    fun ω => by linear_combination (F ω * G ω) * hs
  have e2 : ∀ ω : Fin N → Bool, (Real.sqrt c * F ω) ^ 2 = c * F ω ^ 2 :=
    fun ω => by linear_combination (F ω ^ 2) * hs
  have e3 : ∀ ω : Fin N → Bool, (Real.sqrt c * G ω) ^ 2 = c * G ω ^ 2 :=
    fun ω => by linear_combination (G ω ^ 2) * hs
  simp only [e1, e2, e3] at hcs
  exact hcs

/-- The characteristic function of the model: `E e^{itT} = ∏_q cos(t a_q)`. -/
lemma mE_cexp {N : ℕ} (a : Fin N → ℝ) (t : ℝ) :
    ∑ ω : Fin N → Bool, ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * (T N a ω : ℂ) * I) =
      ∏ q : Fin N, ((Real.cos (t * a q) : ℝ) : ℂ) := by
  have h1 : ∀ ω : Fin N → Bool, Complex.exp ((t : ℂ) * (T N a ω : ℂ) * I) =
      ∏ q : Fin N, (fun (q : Fin N) (b : Bool) =>
        Complex.exp (((t * a q * sgn b : ℝ) : ℂ) * I)) q (ω q) := by
    intro ω
    simp only [T]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_prod_bool N (fun (q : Fin N) (b : Bool) =>
    Complex.exp (((t * a q * sgn b : ℝ) : ℂ) * I))]
  have h2 : ∀ q : Fin N, Complex.exp (((t * a q * sgn true : ℝ) : ℂ) * I) +
      Complex.exp (((t * a q * sgn false : ℝ) : ℂ) * I) = 2 * ((Real.cos (t * a q) : ℝ) : ℂ) := by
    intro q
    rw [Complex.ofReal_cos, Complex.two_cos]
    simp [sgn]
  simp_rw [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N two_ne_zero), one_mul]

/-! ## The Kronecker symbol at primes and at products -/

lemma kronecker_one_right (D : ℤ) : kronecker D 1 = 1 := by
  simp [kronecker]

lemma kronecker_prod {k : ℕ} (D : ℤ) (g : Fin k → ℕ) :
    kronecker D (∏ i : Fin k, g i) = ∏ i : Fin k, kronecker D (g i) := by
  let kh : ℕ →* ℤ := ⟨⟨kronecker D, kronecker_one_right D⟩, kronecker_mul D⟩
  exact map_prod kh g univ

lemma kronecker_two (D : ℤ) :
    kronecker D 2 = if Even D then (0 : ℤ) else ZMod.χ₈ (D : ZMod 8) := by
  simp [kronecker, Nat.Prime.factorization_self Nat.prime_two]

lemma kronecker_odd_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (D : ℤ) :
    kronecker D p = jacobiSym D p := by
  have hnd : ¬ 2 ∣ p := by
    intro h
    exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm
  simp [kronecker, hp.ne_zero, Nat.factorization_eq_zero_of_not_dvd hnd]

lemma kronecker_prime_of_dvd {p : ℕ} (hp : p.Prime) {D : ℤ} (h : (p : ℤ) ∣ D) :
    kronecker D p = 0 := by
  by_cases h2 : p = 2
  · subst h2
    rw [kronecker_two, ite_eq_left (even_iff_two_dvd.2 (by exact_mod_cast h))]
  · rw [kronecker_odd_prime hp h2, jacobiSym.eq_zero_iff]
    refine ⟨hp.ne_zero, ?_⟩
    rw [Int.gcd_eq_natAbs_right h]
    simpa using hp.ne_one

lemma kronecker_prime_sq {p : ℕ} (hp : p.Prime) {D : ℤ} (h : ¬ (p : ℤ) ∣ D) :
    kronecker D p ^ 2 = 1 := by
  by_cases h2 : p = 2
  · subst h2
    have hD : ¬ Even D := fun he => h (by exact_mod_cast even_iff_two_dvd.1 he)
    rw [kronecker_two, ite_eq_right hD, ZMod.χ₈_int_eq_if_mod_eight]
    have : D % 2 ≠ 0 := by
      intro h0; exact hD (Int.even_iff.2 h0)
    rw [ite_eq_right this]
    split_ifs <;> norm_num
  · rw [kronecker_odd_prime hp h2]
    apply jacobiSym.sq_one
    have hcop : Nat.Coprime p D.natAbs := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd; exact h (Int.natCast_dvd.2 hd)
    rw [Int.gcd_comm]
    simpa [Int.gcd, Nat.Coprime] using hcop

/-- A product of primes in which some prime occurs an odd number of times is not a square. -/
lemma not_isSquare_prod {N k : ℕ} (g : Fin k → Fin N) (hp : ∀ i : Fin k, (g i : ℕ).Prime)
    (h : ¬ EvenMult g) : ¬ IsSquare (∏ i : Fin k, (g i : ℕ)) := by
  unfold EvenMult at h
  push Not at h
  obtain ⟨q, hq⟩ := h
  have hfac : (∏ i : Fin k, (g i : ℕ)).factorization q = mult g q := by
    rw [Nat.factorization_prod (fun i _ => (hp i).ne_zero), Finset.sum_apply']
    simp_rw [fun i => (hp i).factorization]
    rw [mult, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.single_apply]
    simp [Fin.val_inj]
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hr
    exact (Finset.prod_ne_zero_iff.2 fun i _ => (hp i).ne_zero) hr
  rw [hr, Nat.factorization_mul hr0 hr0, Finsupp.add_apply] at hfac
  exact (Nat.not_even_iff_odd.2 hq) ⟨_, hfac.symm⟩

lemma prod_val_le {N k : ℕ} (g : Fin k → Fin N) : (∏ i : Fin k, (g i : ℕ)) ≤ N ^ k := by
  calc (∏ i : Fin k, (g i : ℕ)) ≤ ∏ _i : Fin k, N :=
        Finset.prod_le_prod fun i _ => (g i).isLt.le
    _ = N ^ k := by simp

/-- For a tuple of primes with even multiplicities, `|∏ χ_D(g_i) - 1| ≤ ∑_j 1_{g_j ∣ D}`. -/
lemma abs_prod_kronecker_sub_one_le {N k : ℕ} (g : Fin k → Fin N)
    (hp : ∀ i : Fin k, (g i : ℕ).Prime) (h : EvenMult g) (D : ℤ) :
    |∏ i : Fin k, (kronecker D (g i) : ℝ) - 1| ≤
      ∑ j : Fin k, if ((g j : ℕ) : ℤ) ∣ D then (1 : ℝ) else 0 := by
  by_cases hd : ∃ j : Fin k, ((g j : ℕ) : ℤ) ∣ D
  · obtain ⟨j, hj⟩ := hd
    have h0 : ∏ i : Fin k, (kronecker D (g i) : ℝ) = 0 :=
      Finset.prod_eq_zero (mem_univ j) (by rw [kronecker_prime_of_dvd (hp j) hj]; simp)
    rw [h0, zero_sub, abs_neg, abs_one]
    calc (1 : ℝ) = if ((g j : ℕ) : ℤ) ∣ D then (1 : ℝ) else 0 := by rw [ite_eq_left hj]
      _ ≤ ∑ j : Fin k, if ((g j : ℕ) : ℤ) ∣ D then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun j : Fin k => if ((g j : ℕ) : ℤ) ∣ D then (1 : ℝ) else 0)
          (fun i _ => by positivity) (mem_univ j)
  · push Not at hd
    have h1 : ∏ i : Fin k, (kronecker D (g i) : ℝ) = 1 := by
      rw [prod_comp_mult (fun q : Fin N => (kronecker D q : ℝ)) g]
      refine Finset.prod_eq_one fun q _ => ?_
      obtain ⟨r, hr⟩ := h q
      by_cases hq : mult g q = 0
      · rw [hq, pow_zero]
      · obtain ⟨i, hi⟩ : ∃ i : Fin k, g i = q := by
          by_contra hne
          push Not at hne
          apply hq
          rw [mult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun i _ => hne i
        have hsq : (kronecker D q : ℝ) ^ 2 = 1 := by
          rw [← hi]
          exact_mod_cast kronecker_prime_sq (hp i) (hd i)
        rw [hr, ← two_mul, pow_mul, hsq, one_pow]
    rw [h1, sub_self, abs_zero]
    exact Finset.sum_nonneg fun j _ => by positivity

/-! ## Comparison of the moments with the model -/

/-- The character sum `∑_q a_q χ_D(q)` over `q < N`. -/
def wS (N : ℕ) (a : Fin N → ℝ) (D : ℤ) : ℝ := ∑ q : Fin N, a q * (kronecker D q : ℝ)

/-- `P(q ∣ D)` under the weights `w` on `auxRange X`. -/
def hdiv (X : ℝ) (w : ℤ → ℝ) (q : ℕ) : ℝ :=
  ∑ D ∈ auxRange X, w D * if (q : ℤ) ∣ D then (1 : ℝ) else 0

/-- `E ∏_i χ_D(g_i)` under the weights `w`. -/
def Wt {N k : ℕ} (X : ℝ) (w : ℤ → ℝ) (g : Fin k → Fin N) : ℝ :=
  ∑ D ∈ auxRange X, w D * ∏ i : Fin k, (kronecker D (g i) : ℝ)

lemma wE_pow_wS {N : ℕ} (k : ℕ) (X : ℝ) (w : ℤ → ℝ) (a : Fin N → ℝ) :
    ∑ D ∈ auxRange X, w D * wS N a D ^ k =
      ∑ g : Fin k → Fin N, (∏ i : Fin k, a (g i)) * Wt X w g := by
  have := wsum_prod_sum (auxRange X) w (fun (q : Fin N) (D : ℤ) => (kronecker D q : ℝ))
    (fun (_ : Fin k) => a)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma hdiv_nonneg {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w) (q : ℕ) :
    0 ≤ hdiv X w q :=
  Finset.sum_nonneg fun D _ => mul_nonneg (hw.1 D) (by positivity)

lemma hdiv_le_one {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w) (q : ℕ) :
    hdiv X w q ≤ 1 := by
  rw [← hw.2.2.1]
  refine Finset.sum_le_sum fun D _ => ?_
  have := hw.1 D
  split_ifs <;> nlinarith

lemma hdiv_le {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w) {q : ℕ} (hq : q.Prime) :
    hdiv X w q ≤ 1 / (q : ℝ) + C₀ * Real.log X * X ^ (-(9 / 10 : ℝ)) := by
  have := hw.2.2.2.2 q hq
  rw [hdiv]
  simp only [mul_ite, mul_one, mul_zero]
  rwa [← Finset.sum_filter]

lemma Wt_nonsq {N k : ℕ} {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w)
    (hX : 1 ≤ X) (g : Fin k → Fin N) (hp : ∀ i : Fin k, (g i : ℕ).Prime)
    (h : ¬ EvenMult g) :
    |Wt X w g| ≤ |C₀| * (N : ℝ) ^ k * Real.log X * X ^ (-(9 / 10 : ℝ)) := by
  have hW : Wt X w g = ∑ D ∈ auxRange X, w D * (kronecker D (∏ i : Fin k, (g i : ℕ)) : ℝ) := by
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [kronecker_prod, Int.cast_prod]
  have hn1 : 1 ≤ ∏ i : Fin k, (g i : ℕ) :=
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (hp i).ne_zero)
  have h41 := hw.2.2.2.1 _ hn1 (not_isSquare_prod g hp h)
  rw [hW]
  refine h41.trans ?_
  have hle : ((∏ i : Fin k, (g i : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast prod_val_le g
  have hXL : 0 ≤ Real.log X * X ^ (-(9 / 10 : ℝ)) :=
    mul_nonneg (Real.log_nonneg hX) (Real.rpow_nonneg (by linarith) _)
  have hC : C₀ * ((∏ i : Fin k, (g i : ℕ) : ℕ) : ℝ) ≤ |C₀| * (N : ℝ) ^ k :=
    calc C₀ * ((∏ i : Fin k, (g i : ℕ) : ℕ) : ℝ)
        ≤ |C₀| * ((∏ i : Fin k, (g i : ℕ) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₀) (Nat.cast_nonneg _)
      _ ≤ |C₀| * (N : ℝ) ^ k := mul_le_mul_of_nonneg_left hle (abs_nonneg C₀)
  calc C₀ * ((∏ i : Fin k, (g i : ℕ) : ℕ) : ℝ) * Real.log X * X ^ (-(9 / 10 : ℝ))
      = C₀ * ((∏ i : Fin k, (g i : ℕ) : ℕ) : ℝ) * (Real.log X * X ^ (-(9 / 10 : ℝ))) := by ring
    _ ≤ |C₀| * (N : ℝ) ^ k * (Real.log X * X ^ (-(9 / 10 : ℝ))) :=
        mul_le_mul_of_nonneg_right hC hXL
    _ = |C₀| * (N : ℝ) ^ k * Real.log X * X ^ (-(9 / 10 : ℝ)) := by ring

lemma Wt_sq {N k : ℕ} {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w)
    (g : Fin k → Fin N) (hp : ∀ i : Fin k, (g i : ℕ).Prime) (h : EvenMult g) :
    |Wt X w g - 1| ≤ ∑ j : Fin k, hdiv X w (g j) := by
  have h1 : Wt X w g - 1 = ∑ D ∈ auxRange X, w D * (∏ i : Fin k, (kronecker D (g i) : ℝ) - 1) := by
    have e : ∑ D ∈ auxRange X, w D * (∏ i : Fin k, (kronecker D (g i) : ℝ) - 1) =
        Wt X w g - ∑ D ∈ auxRange X, w D := by
      rw [Wt, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun D _ => by ring
    rw [e, hw.2.2.1]
  rw [h1]
  calc |∑ D ∈ auxRange X, w D * (∏ i : Fin k, (kronecker D (g i) : ℝ) - 1)|
      ≤ ∑ D ∈ auxRange X, |w D * (∏ i : Fin k, (kronecker D (g i) : ℝ) - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ D ∈ auxRange X, w D * ∑ j : Fin k, if ((g j : ℕ) : ℤ) ∣ D then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun D _ => ?_
        rw [abs_mul, abs_of_nonneg (hw.1 D)]
        exact mul_le_mul_of_nonneg_left (abs_prod_kronecker_sub_one_le g hp h D) (hw.1 D)
    _ = ∑ j : Fin k, hdiv X w (g j) := by
        simp only [hdiv, Finset.mul_sum]
        exact Finset.sum_comm

/-- The coefficient vectors for the divisibility error: `|a_q| h_q` at index `j`, `|a_q|`
elsewhere. -/
def bvec {N k : ℕ} (a h : Fin N → ℝ) (j i : Fin k) (q : Fin N) : ℝ :=
  |a q| * if i = j then h q else 1

lemma prod_bvec {N k : ℕ} (a h : Fin N → ℝ) (j : Fin k) (g : Fin k → Fin N) :
    ∏ i : Fin k, bvec a h j i (g i) = (∏ i : Fin k, |a (g i)|) * h (g j) := by
  simp only [bvec, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' univ j (fun i => h (g i))]
  simp

lemma prod_T_bvec {N k : ℕ} (a h : Fin N → ℝ) (j : Fin k) (ω : Fin N → Bool) :
    ∏ i : Fin k, T N (bvec a h j i) ω =
      T N (fun q : Fin N => |a q| * h q) ω * T N (fun q : Fin N => |a q|) ω ^ (k - 1) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
  have e1 : T N (bvec a h j j) ω = T N (fun q : Fin N => |a q| * h q) ω := by
    simp [T, bvec]
  have e2 : ∀ i ∈ univ.erase j, T N (bvec a h j i) ω = T N (fun q : Fin N => |a q|) ω := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [T, bvec, hij]
  rw [e1, Finset.prod_congr rfl e2, Finset.prod_const, Finset.card_erase_of_mem (mem_univ j),
    Finset.card_univ, Fintype.card_fin]

/-- **Comparison of the moments.** The `k`-th moment of `∑_q a_q χ_D(q)` under (4.1) differs
from that of the model `∑_q a_q ε_q` by at most the nonsquare contribution plus the
divisibility error. -/
lemma moment_diff_le {N : ℕ} (k : ℕ) {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w)
    (hX : 1 ≤ X) (a : Fin N → ℝ) (ha : ∀ q : Fin N, a q ≠ 0 → (q : ℕ).Prime) :
    |∑ D ∈ auxRange X, w D * wS N a D ^ k - mE N (fun ω : Fin N → Bool => T N a ω ^ k)| ≤
      |C₀| * (N : ℝ) ^ k * Real.log X * X ^ (-(9 / 10 : ℝ)) * (∑ q : Fin N, |a q|) ^ k +
      k * (Real.sqrt (∑ q : Fin N, (|a q| * hdiv X w q) ^ 2) *
        Real.sqrt (mE N (fun ω : Fin N → Bool =>
          T N (fun q : Fin N => |a q|) ω ^ (2 * (k - 1))))) := by
  set B : ℝ := |C₀| * (N : ℝ) ^ k * Real.log X * X ^ (-(9 / 10 : ℝ)) with hB
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hX))
      (Real.rpow_nonneg (by linarith) _)
  set h : Fin N → ℝ := fun q : Fin N => hdiv X w q with hh
  rw [wE_pow_wS, mE_pow_T, ← Finset.sum_sub_distrib]
  have hterm : ∀ g : Fin k → Fin N,
      |(∏ i : Fin k, a (g i)) * Wt X w g -
          (∏ i : Fin k, a (g i)) * (if EvenMult g then (1 : ℝ) else 0)| ≤
        B * ∏ i : Fin k, |a (g i)| +
          ∑ j : Fin k, (∏ i : Fin k, bvec a h j i (g i)) * (if EvenMult g then (1 : ℝ) else 0) := by
    intro g
    simp_rw [prod_bvec]
    by_cases hz : ∃ i : Fin k, a (g i) = 0
    · obtain ⟨i, hi⟩ := hz
      have h0 : ∏ i : Fin k, a (g i) = 0 := Finset.prod_eq_zero (mem_univ i) hi
      have h0' : ∏ i : Fin k, |a (g i)| = 0 := Finset.prod_eq_zero (mem_univ i) (by simp [hi])
      simp [h0, h0']
    · push Not at hz
      have hp : ∀ i : Fin k, (g i : ℕ).Prime := fun i => ha _ (hz i)
      rw [← mul_sub, abs_mul, Finset.abs_prod]
      have hP : 0 ≤ ∏ i : Fin k, |a (g i)| := Finset.prod_nonneg fun i _ => abs_nonneg _
      by_cases hE : EvenMult g
      · simp only [ite_eq_left hE, mul_one]
        calc (∏ i : Fin k, |a (g i)|) * |Wt X w g - 1|
            ≤ (∏ i : Fin k, |a (g i)|) * ∑ j : Fin k, h (g j) :=
              mul_le_mul_of_nonneg_left (Wt_sq hw g hp hE) hP
          _ = ∑ j : Fin k, (∏ i : Fin k, |a (g i)|) * h (g j) := Finset.mul_sum _ _ _
          _ ≤ B * ∏ i : Fin k, |a (g i)| + ∑ j : Fin k, (∏ i : Fin k, |a (g i)|) * h (g j) :=
              le_add_of_nonneg_left (mul_nonneg hB0 hP)
      · simp only [ite_eq_right hE, mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
        calc (∏ i : Fin k, |a (g i)|) * |Wt X w g| ≤ (∏ i : Fin k, |a (g i)|) * B :=
              mul_le_mul_of_nonneg_left (Wt_nonsq hw hX g hp hE) hP
          _ = B * ∏ i : Fin k, |a (g i)| := mul_comm _ _
  have hCS : ∀ j : Fin k, mE N (fun ω : Fin N → Bool => ∏ i : Fin k, T N (bvec a h j i) ω) ≤
      Real.sqrt (∑ q : Fin N, (|a q| * hdiv X w q) ^ 2) *
        Real.sqrt (mE N (fun ω : Fin N → Bool =>
          T N (fun q : Fin N => |a q|) ω ^ (2 * (k - 1)))) := by
    intro j
    simp_rw [prod_T_bvec]
    refine (le_abs_self _).trans ((abs_mE_mul_le _ _).trans ?_)
    rw [mE_sq_T]
    simp_rw [← pow_mul, mul_comm (k - 1) 2]
    rfl
  calc |∑ g : Fin k → Fin N, ((∏ i : Fin k, a (g i)) * Wt X w g -
          (∏ i : Fin k, a (g i)) * (if EvenMult g then (1 : ℝ) else 0))|
      ≤ ∑ g : Fin k → Fin N, |(∏ i : Fin k, a (g i)) * Wt X w g -
          (∏ i : Fin k, a (g i)) * (if EvenMult g then (1 : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : Fin k → Fin N, (B * ∏ i : Fin k, |a (g i)| +
          ∑ j : Fin k, (∏ i : Fin k, bvec a h j i (g i)) * (if EvenMult g then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun g _ => hterm g
    _ = B * (∑ q : Fin N, |a q|) ^ k +
          ∑ j : Fin k, mE N (fun ω : Fin N → Bool => ∏ i : Fin k, T N (bvec a h j i) ω) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        · rw [← Fintype.prod_sum (fun (_ : Fin k) (q : Fin N) => |a q|)]
          simp
        · exact Finset.sum_congr rfl fun j _ => (mE_prod_T _).symm
    _ ≤ B * (∑ q : Fin N, |a q|) ^ k + ∑ _j : Fin k,
          Real.sqrt (∑ q : Fin N, (|a q| * hdiv X w q) ^ 2) *
            Real.sqrt (mE N (fun ω : Fin N → Bool =>
              T N (fun q : Fin N => |a q|) ω ^ (2 * (k - 1)))) := by
        gcongr with j
        exact hCS j
    _ = B * (∑ q : Fin N, |a q|) ^ k +
          k * (Real.sqrt (∑ q : Fin N, (|a q| * hdiv X w q) ^ 2) *
            Real.sqrt (mE N (fun ω : Fin N → Bool =>
              T N (fun q : Fin N => |a q|) ω ^ (2 * (k - 1))))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Characteristic functions -/

/-- Taylor's bound for a weighted average of `e^{itZ}`. -/
lemma norm_wsum_cexp_sub_le {α : Type*} (s : Finset α) (μ : α → ℝ) (hμ : ∀ x ∈ s, 0 ≤ μ x)
    (Z : α → ℝ) (t : ℝ) (n : ℕ) :
    ‖∑ x ∈ s, (μ x : ℂ) * Complex.exp ((t : ℂ) * (Z x : ℂ) * I) -
        ∑ k ∈ range n, ((t : ℂ) * I) ^ k / (k ! : ℂ) * ((∑ x ∈ s, μ x * Z x ^ k : ℝ) : ℂ)‖ ≤
      |t| ^ n / (n ! : ℝ) * ∑ x ∈ s, μ x * |Z x| ^ n := by
  have e : ∑ k ∈ range n, ((t : ℂ) * I) ^ k / (k ! : ℂ) * ((∑ x ∈ s, μ x * Z x ^ k : ℝ) : ℂ) =
      ∑ x ∈ s, (μ x : ℂ) * ∑ k ∈ range n, (((t * Z x : ℝ) : ℂ) * I) ^ k / (k ! : ℂ) := by
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e, ← Finset.sum_sub_distrib]
  calc ‖∑ x ∈ s, ((μ x : ℂ) * Complex.exp ((t : ℂ) * (Z x : ℂ) * I) -
        (μ x : ℂ) * ∑ k ∈ range n, (((t * Z x : ℝ) : ℂ) * I) ^ k / (k ! : ℂ))‖
      ≤ ∑ x ∈ s, ‖(μ x : ℂ) * Complex.exp ((t : ℂ) * (Z x : ℂ) * I) -
          (μ x : ℂ) * ∑ k ∈ range n, (((t * Z x : ℝ) : ℂ) * I) ^ k / (k ! : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x ∈ s, μ x * (|t * Z x| ^ n / (n ! : ℝ)) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ x hx)]
        refine mul_le_mul_of_nonneg_left ?_ (hμ x hx)
        have := norm_cexp_sub_sum_le n (t * Z x)
        convert this using 3
        push_cast; ring
    _ = |t| ^ n / (n ! : ℝ) * ∑ x ∈ s, μ x * |Z x| ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, mul_pow]; ring

/-- The difference of the `k`-th moments under the weights and in the model. -/
def momDiff (X : ℝ) (w : ℤ → ℝ) (N : ℕ) (a : Fin N → ℝ) (k : ℕ) : ℝ :=
  |∑ D ∈ auxRange X, w D * wS N a D ^ k - mE N (fun ω : Fin N → Bool => T N a ω ^ k)|

/-- **Comparison of the characteristic functions** for fixed `X`. -/
lemma charfun_diff_le {N : ℕ} {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w)
    (a : Fin N → ℝ) (t : ℝ) (m : ℕ) (l : ℝ) (hl : 0 < l) :
    ‖∑ D ∈ auxRange X, (w D : ℂ) * Complex.exp ((t : ℂ) * (wS N a D : ℂ) * I) -
        ∏ q : Fin N, ((Real.cos (t * a q) : ℝ) : ℂ)‖ ≤
      ∑ k ∈ range (2 * m + 1), |t| ^ k / (k ! : ℝ) * momDiff X w N a k +
        4 * (|t| / l) ^ (2 * m) * Real.exp (l ^ 2 * (∑ q : Fin N, a q ^ 2) / 2) := by
  set n := 2 * m with hn
  have hev : Even n := even_two_mul m
  -- the two Taylor expansions
  have hA := norm_wsum_cexp_sub_le (auxRange X) w (fun D _ => hw.1 D) (wS N a) t n
  have hB := norm_wsum_cexp_sub_le (univ : Finset (Fin N → Bool)) (fun _ => ((2 : ℝ) ^ N)⁻¹)
    (fun _ _ => by positivity) (T N a) t n
  rw [mE_cexp a t] at hB
  have eA : ∑ x ∈ auxRange X, w x * |wS N a x| ^ n = ∑ x ∈ auxRange X, w x * wS N a x ^ n :=
    Finset.sum_congr rfl fun x _ => by rw [hev.pow_abs]
  have eB : ∑ x : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * |T N a x| ^ n =
      mE N (fun ω : Fin N → Bool => T N a ω ^ n) :=
    Finset.sum_congr rfl fun x _ => by rw [hev.pow_abs]
  rw [eA] at hA
  rw [eB] at hB
  set Pw := ∑ k ∈ range n, ((t : ℂ) * I) ^ k / (k ! : ℂ) *
    ((∑ D ∈ auxRange X, w D * wS N a D ^ k : ℝ) : ℂ) with hPw
  set Pe := ∑ k ∈ range n, ((t : ℂ) * I) ^ k / (k ! : ℂ) *
    ((∑ ω : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * T N a ω ^ k : ℝ) : ℂ) with hPe
  have hP : ‖Pw - Pe‖ ≤ ∑ k ∈ range n, |t| ^ k / (k ! : ℝ) * momDiff X w N a k := by
    rw [hPw, hPe, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Complex.norm_natCast, Real.norm_eq_abs, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    rfl
  have hmom : ∑ D ∈ auxRange X, w D * wS N a D ^ n ≤
      mE N (fun ω : Fin N → Bool => T N a ω ^ n) + momDiff X w N a n := by
    have := le_abs_self (∑ D ∈ auxRange X, w D * wS N a D ^ n -
      mE N (fun ω : Fin N → Bool => T N a ω ^ n))
    rw [momDiff]; linarith
  have hsub := mE_pow_le a m l hl
  have hmE0 : 0 ≤ mE N (fun ω : Fin N → Bool => T N a ω ^ n) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (by positivity) (hev.pow_nonneg _)
  have htn : 0 ≤ |t| ^ n / (n ! : ℝ) := by positivity
  have hsplit : ∑ k ∈ range (n + 1), |t| ^ k / (k ! : ℝ) * momDiff X w N a k =
      ∑ k ∈ range n, |t| ^ k / (k ! : ℝ) * momDiff X w N a k +
        |t| ^ n / (n ! : ℝ) * momDiff X w N a n := Finset.sum_range_succ _ _
  have hfac : |t| ^ n / (n ! : ℝ) * (2 * (n ! : ℝ) / l ^ n) = 2 * (|t| / l) ^ n := by
    have : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have : l ^ n ≠ 0 := pow_ne_zero _ hl.ne'
    rw [div_pow]; field_simp
  have hE0 : 0 ≤ Real.exp (l ^ 2 * (∑ q : Fin N, a q ^ 2) / 2) := (Real.exp_pos _).le
  calc ‖∑ D ∈ auxRange X, (w D : ℂ) * Complex.exp ((t : ℂ) * (wS N a D : ℂ) * I) -
        ∏ q : Fin N, ((Real.cos (t * a q) : ℝ) : ℂ)‖
      ≤ ‖∑ D ∈ auxRange X, (w D : ℂ) * Complex.exp ((t : ℂ) * (wS N a D : ℂ) * I) - Pw‖ +
          ‖Pw - Pe‖ + ‖Pe - ∏ q : Fin N, ((Real.cos (t * a q) : ℝ) : ℂ)‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ Pe _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ Pw _) _)
    _ ≤ |t| ^ n / (n ! : ℝ) * ∑ D ∈ auxRange X, w D * wS N a D ^ n +
          ∑ k ∈ range n, |t| ^ k / (k ! : ℝ) * momDiff X w N a k +
          |t| ^ n / (n ! : ℝ) * mE N (fun ω : Fin N → Bool => T N a ω ^ n) := by
        refine add_le_add (add_le_add hA hP) ?_
        rw [norm_sub_rev]; exact hB
    _ ≤ |t| ^ n / (n ! : ℝ) * (mE N (fun ω : Fin N → Bool => T N a ω ^ n) + momDiff X w N a n) +
          ∑ k ∈ range n, |t| ^ k / (k ! : ℝ) * momDiff X w N a k +
          |t| ^ n / (n ! : ℝ) * mE N (fun ω : Fin N → Bool => T N a ω ^ n) := by gcongr
    _ = ∑ k ∈ range (n + 1), |t| ^ k / (k ! : ℝ) * momDiff X w N a k +
          2 * (|t| ^ n / (n ! : ℝ) * mE N (fun ω : Fin N → Bool => T N a ω ^ n)) := by
        rw [hsplit]; ring
    _ ≤ ∑ k ∈ range (n + 1), |t| ^ k / (k ! : ℝ) * momDiff X w N a k +
          2 * (|t| ^ n / (n ! : ℝ) * (2 * (n ! : ℝ) / l ^ n *
            Real.exp (l ^ 2 * (∑ q : Fin N, a q ^ 2) / 2))) := by gcongr
    _ = ∑ k ∈ range (n + 1), |t| ^ k / (k ! : ℝ) * momDiff X w N a k +
          4 * (|t| / l) ^ n * Real.exp (l ^ 2 * (∑ q : Fin N, a q ^ 2) / 2) := by
        rw [← mul_assoc (|t| ^ n / (n ! : ℝ)), hfac]; ring

/-! ## The Gaussian limit of the model -/

lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hf' : ∀ i ∈ s, |f i| ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, |g i| ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h1 := ih hf' hg'
    have hfx := hf x (Finset.mem_insert_self x s)
    have hpg : |∏ i ∈ s, g i| ≤ 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) hg'
    have e : f x * ∏ i ∈ s, f i - g x * ∏ i ∈ s, g i =
        f x * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f x - g x) * ∏ i ∈ s, g i := by ring
    rw [e]
    calc |f x * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f x - g x) * ∏ i ∈ s, g i|
        ≤ |f x| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| + |f x - g x| * |∏ i ∈ s, g i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * ∑ i ∈ s, |f i - g i| + |f x - g x| * 1 := by
          gcongr
      _ = |f x - g x| + ∑ i ∈ s, |f i - g i| := by ring

lemma abs_cos_sub_exp_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - Real.exp (-(x ^ 2 / 2))| ≤ x ^ 4 := by
  have h1 := Real.cos_bound hx
  have hy : |(-(x ^ 2 / 2))| ≤ 1 := by
    rw [abs_neg, abs_div, abs_two, abs_of_nonneg (sq_nonneg x)]
    have : x ^ 2 ≤ 1 := by
      have := abs_le.1 hx; nlinarith
    linarith
  have h2 := Real.abs_exp_sub_one_sub_id_le hy
  have h4 : |x| ^ 4 = x ^ 4 := (even_two_mul 2).pow_abs x
  rw [h4] at h1
  have e : Real.cos x - Real.exp (-(x ^ 2 / 2)) =
      (Real.cos x - (1 - x ^ 2 / 2)) - (Real.exp (-(x ^ 2 / 2)) - 1 - -(x ^ 2 / 2)) := by ring
  rw [e]
  calc |(Real.cos x - (1 - x ^ 2 / 2)) - (Real.exp (-(x ^ 2 / 2)) - 1 - -(x ^ 2 / 2))|
      ≤ |Real.cos x - (1 - x ^ 2 / 2)| + |Real.exp (-(x ^ 2 / 2)) - 1 - -(x ^ 2 / 2)| :=
        abs_sub _ _
    _ ≤ x ^ 4 * (5 / 96) + (-(x ^ 2 / 2)) ^ 2 := add_le_add h1 h2
    _ ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2)]

/-- `∏_q cos(t a_q)` is close to `exp(-t² ∑ a²/2)` when `max |t a_q| ≤ 1`. -/
lemma abs_prod_cos_sub_le {N : ℕ} (a : Fin N → ℝ) (t M : ℝ) (hM : ∀ q : Fin N, |a q| ≤ M)
    (htM : |t| * M ≤ 1) :
    |∏ q : Fin N, Real.cos (t * a q) - Real.exp (-(t ^ 2 * (∑ q : Fin N, a q ^ 2) / 2))| ≤
      t ^ 4 * M ^ 2 * ∑ q : Fin N, a q ^ 2 := by
  have he : Real.exp (-(t ^ 2 * (∑ q : Fin N, a q ^ 2) / 2)) =
      ∏ q : Fin N, Real.exp (-((t * a q) ^ 2 / 2)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hta : ∀ q : Fin N, |t * a q| ≤ 1 := fun q => by
    rw [abs_mul]
    calc |t| * |a q| ≤ |t| * M := mul_le_mul_of_nonneg_left (hM q) (abs_nonneg t)
      _ ≤ 1 := htM
  rw [he]
  refine (abs_prod_sub_prod_le univ _ _ (fun q _ => Real.abs_cos_le_one _) (fun q _ => ?_)).trans ?_
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (t * a q)])
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => (abs_cos_sub_exp_le (hta q)).trans ?_
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM q)
    have : (a q) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM q) 2
    calc (t * a q) ^ 4 = t ^ 4 * (a q) ^ 2 * (a q) ^ 2 := by ring
      _ ≤ t ^ 4 * M ^ 2 * (a q) ^ 2 := by gcongr

/-! ## Limits -/

lemma tendsto_log_mul_rpow_neg {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℝ => Real.log X * X ^ (-r)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  rw [Real.rpow_neg hX.le, div_eq_mul_inv]

lemma natCast_succ_pow_le {Y k : ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hY : (Y : ℝ) ^ (2 * k) ≤ X ^ (1 / 2 : ℝ)) :
    ((Y + 1 : ℕ) : ℝ) ^ (2 * k) ≤ 2 * 4 ^ k * X ^ (1 / 2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have h4 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rcases Nat.eq_zero_or_pos Y with hY0 | hY0
  · subst hY0
    simp only [zero_add, Nat.cast_one, one_pow]
    have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  · have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY0
    have : ((Y + 1 : ℕ) : ℝ) ≤ 2 * Y := by push_cast; linarith
    calc ((Y + 1 : ℕ) : ℝ) ^ (2 * k) ≤ (2 * (Y : ℝ)) ^ (2 * k) := by gcongr
      _ = 4 ^ k * (Y : ℝ) ^ (2 * k) := by rw [mul_pow, h4]
      _ ≤ 4 ^ k * X ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ 2 * 4 ^ k * X ^ (1 / 2 : ℝ) := by
          have : (0 : ℝ) ≤ 4 ^ k * X ^ (1 / 2 : ℝ) := by positivity
          linarith

/-- The nonsquare contribution of `moment_diff_le` is at most a constant times `L X^{-2/5}`. -/
lemma nonsq_term_le {N k : ℕ} {X C₀ : ℝ} (hX : 1 ≤ X) (a : Fin N → ℝ)
    (ha1 : ∀ q : Fin N, |a q| ≤ 1) (hN : (N : ℝ) ^ (2 * k) ≤ 2 * 4 ^ k * X ^ (1 / 2 : ℝ)) :
    |C₀| * (N : ℝ) ^ k * Real.log X * X ^ (-(9 / 10 : ℝ)) * (∑ q : Fin N, |a q|) ^ k ≤
      |C₀| * (2 * 4 ^ k) * (Real.log X * X ^ (-(2 / 5 : ℝ))) := by
  have hX0 : 0 < X := by linarith
  have hsum : ∑ q : Fin N, |a q| ≤ N := by
    have := Finset.sum_le_card_nsmul (univ : Finset (Fin N)) (fun q => |a q|) 1
      (fun q _ => ha1 q)
    simpa using this
  have hpow : (∑ q : Fin N, |a q|) ^ k ≤ (N : ℝ) ^ k :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun q _ => abs_nonneg _) hsum k
  have hL : 0 ≤ Real.log X * X ^ (-(9 / 10 : ℝ)) :=
    mul_nonneg (Real.log_nonneg hX) (Real.rpow_nonneg hX0.le _)
  have hrp : X ^ (1 / 2 : ℝ) * X ^ (-(9 / 10 : ℝ)) = X ^ (-(2 / 5 : ℝ)) := by
    rw [← Real.rpow_add hX0]; norm_num
  calc |C₀| * (N : ℝ) ^ k * Real.log X * X ^ (-(9 / 10 : ℝ)) * (∑ q : Fin N, |a q|) ^ k
      = |C₀| * ((N : ℝ) ^ k * (∑ q : Fin N, |a q|) ^ k) * (Real.log X * X ^ (-(9 / 10 : ℝ))) := by
        ring
    _ ≤ |C₀| * ((N : ℝ) ^ k * (N : ℝ) ^ k) * (Real.log X * X ^ (-(9 / 10 : ℝ))) := by
        gcongr
    _ = |C₀| * (N : ℝ) ^ (2 * k) * (Real.log X * X ^ (-(9 / 10 : ℝ))) := by
        rw [two_mul, pow_add]
    _ ≤ |C₀| * (2 * 4 ^ k * X ^ (1 / 2 : ℝ)) * (Real.log X * X ^ (-(9 / 10 : ℝ))) := by
        gcongr
    _ = |C₀| * (2 * 4 ^ k) * (Real.log X * (X ^ (1 / 2 : ℝ) * X ^ (-(9 / 10 : ℝ)))) := by ring
    _ = |C₀| * (2 * 4 ^ k) * (Real.log X * X ^ (-(2 / 5 : ℝ))) := by rw [hrp]

/-- The divisibility term of `moment_diff_le`. -/
lemma div_term_le {N : ℕ} {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w) (a : Fin N → ℝ)
    (ha : ∀ q : Fin N, a q ≠ 0 → (q : ℕ).Prime) :
    ∑ q : Fin N, (|a q| * hdiv X w q) ^ 2 ≤
      ∑ q : Fin N, a q ^ 2 / (q : ℝ) +
        C₀ * (Real.log X * X ^ (-(9 / 10 : ℝ))) * ∑ q : Fin N, a q ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases hq : a q = 0
  · simp [hq]
  have h0 := hdiv_nonneg hw q
  have h1 := hdiv_le_one hw q
  have h2 := hdiv_le hw (ha q hq)
  have ha2 : 0 ≤ a q ^ 2 := sq_nonneg _
  calc (|a q| * hdiv X w q) ^ 2 = a q ^ 2 * (hdiv X w q * hdiv X w q) := by
        rw [mul_pow, sq_abs]; ring
    _ ≤ a q ^ 2 * (hdiv X w q * 1) := by gcongr
    _ ≤ a q ^ 2 * (1 / (q : ℝ) + C₀ * Real.log X * X ^ (-(9 / 10 : ℝ))) := by
        rw [mul_one]; gcongr
    _ = a q ^ 2 / (q : ℝ) + C₀ * (Real.log X * X ^ (-(9 / 10 : ℝ))) * a q ^ 2 := by ring

section Limits

variable {C₀ σ2 : ℝ} {w : ℝ → ℤ → ℝ} {Y : ℝ → ℕ} {v : ℝ → ℕ → ℝ}

/-- The coefficient vector at `X`, indexed by `Fin (Y X + 1)`. -/
def av (Y : ℝ → ℕ) (v : ℝ → ℕ → ℝ) (X : ℝ) : Fin (Y X + 1) → ℝ := fun q : Fin (Y X + 1) => v X q

lemma sum_sq_av (X : ℝ) :
    ∑ q : Fin (Y X + 1), av Y v X q ^ 2 = ∑ p ∈ range (Y X + 1), v X p ^ 2 :=
  Fin.sum_univ_eq_sum_range (fun p => v X p ^ 2) _

lemma sum_sq_div_av (X : ℝ) :
    ∑ q : Fin (Y X + 1), av Y v X q ^ 2 / ((q : ℕ) : ℝ) =
      ∑ p ∈ range (Y X + 1), v X p ^ 2 / (p : ℝ) :=
  Fin.sum_univ_eq_sum_range (fun p => v X p ^ 2 / (p : ℝ)) _

lemma av_prime (hv : ∀ (X : ℝ) (p : ℕ), (¬ p.Prime ∨ Y X < p) → v X p = 0) (X : ℝ)
    (q : Fin (Y X + 1)) (hq : av Y v X q ≠ 0) : (q : ℕ).Prime := by
  by_contra h
  exact hq (hv X q (Or.inl h))

lemma sigma_nonneg (hvar : Tendsto (fun X : ℝ => ∑ p ∈ range (Y X + 1), v X p ^ (2 : ℕ))
    atTop (𝓝 σ2)) : 0 ≤ σ2 :=
  ge_of_tendsto' hvar fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `∑_p v_p²/p → 0`: split at a fixed prime and use `max |v_p| → 0`. -/
lemma tendsto_sum_sq_div (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p : ℕ, |v X p| ≤ ε)
    (hvar : Tendsto (fun X : ℝ => ∑ p ∈ range (Y X + 1), v X p ^ (2 : ℕ)) atTop (𝓝 σ2)) :
    Tendsto (fun X : ℝ => ∑ p ∈ range (Y X + 1), v X p ^ 2 / (p : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_nat_gt (4 * (|σ2| + 1) / ε)
  have hP0 : (0 : ℝ) < P := lt_of_le_of_lt (by positivity) hP
  set δ : ℝ := min 1 (ε / (4 * P)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (4 * P) := min_le_right _ _
  filter_upwards [hmax δ hδ0, hvar.eventually_lt_const (lt_add_one σ2)] with X hX hs
  have hnn : 0 ≤ ∑ p ∈ range (Y X + 1), v X p ^ 2 / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hpt : ∀ p ∈ range (Y X + 1), v X p ^ 2 / (p : ℝ) ≤
      (if p < P then v X p ^ 2 else 0) + v X p ^ 2 / (P : ℝ) := by
    intro p _
    by_cases hp : p < P
    · rw [ite_eq_left hp]
      have h1 : v X p ^ 2 / (p : ℝ) ≤ v X p ^ 2 := by
        rcases Nat.eq_zero_or_pos p with h0 | h0
        · subst h0; simp only [Nat.cast_zero, div_zero]; positivity
        · exact div_le_self (sq_nonneg _) (by exact_mod_cast h0)
      have h2 : 0 ≤ v X p ^ 2 / (P : ℝ) := div_nonneg (sq_nonneg _) hP0.le
      linarith
    · rw [ite_eq_right hp, zero_add]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hP0 (by exact_mod_cast not_lt.1 hp)
  have hsmall : ∑ p ∈ range (Y X + 1), (if p < P then v X p ^ 2 else 0) ≤ P * δ ^ 2 := by
    rw [← Finset.sum_filter]
    have hc : #((range (Y X + 1)).filter (fun p => p < P)) ≤ P := by
      calc #((range (Y X + 1)).filter (fun p => p < P)) ≤ #(range P) := by
            refine Finset.card_le_card fun p hp => ?_
            exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
        _ = P := Finset.card_range P
    calc ∑ p ∈ (range (Y X + 1)).filter (fun p => p < P), v X p ^ 2
        ≤ ∑ p ∈ (range (Y X + 1)).filter (fun p => p < P), δ ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hX p) 2
      _ = #((range (Y X + 1)).filter (fun p => p < P)) * δ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ P * δ ^ 2 := by gcongr
  have hPδ : (P : ℝ) * δ ^ 2 ≤ ε / 4 := by
    calc (P : ℝ) * δ ^ 2 ≤ P * δ := by
          gcongr; nlinarith
      _ ≤ P * (ε / (4 * P)) := by gcongr
      _ = ε / 4 := by field_simp
  have hsP : (∑ p ∈ range (Y X + 1), v X p ^ 2) / (P : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hP0]
    have h1 : 4 * (|σ2| + 1) < ε * P := by
      have := (div_lt_iff₀ hε).1 hP
      linarith
    have h2 : σ2 ≤ |σ2| := le_abs_self σ2
    nlinarith
  calc ∑ p ∈ range (Y X + 1), v X p ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ range (Y X + 1), ((if p < P then v X p ^ 2 else 0) + v X p ^ 2 / (P : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = ∑ p ∈ range (Y X + 1), (if p < P then v X p ^ 2 else 0) +
          (∑ p ∈ range (Y X + 1), v X p ^ 2) / (P : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
    _ < ε / 4 + ε / 2 := by linarith
    _ < ε := by linarith

/-- **The moments converge to those of the model.** -/
theorem tendsto_momDiff (hw : ∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X))
    (hv : ∀ (X : ℝ) (p : ℕ), (¬ p.Prime ∨ Y X < p) → v X p = 0)
    (hY : ∀ r : ℕ, ∀ᶠ X in atTop, (Y X : ℝ) ^ r ≤ X ^ (1 / 2 : ℝ))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p : ℕ, |v X p| ≤ ε)
    (hvar : Tendsto (fun X : ℝ => ∑ p ∈ range (Y X + 1), v X p ^ (2 : ℕ)) atTop (𝓝 σ2))
    (k : ℕ) :
    Tendsto (fun X : ℝ => momDiff X (w X) (Y X + 1) (av Y v X) k) atTop (𝓝 0) := by
  set K : ℝ := Real.sqrt (2 * ((2 * (k - 1)) ! : ℝ) / 1 ^ (2 * (k - 1)) *
    Real.exp (1 ^ 2 * (σ2 + 1) / 2)) with hK
  set g : ℝ → ℝ := fun X => |C₀| * (2 * 4 ^ k) * (Real.log X * X ^ (-(2 / 5 : ℝ))) +
    k * (Real.sqrt (∑ p ∈ range (Y X + 1), v X p ^ 2 / (p : ℝ) +
      C₀ * (Real.log X * X ^ (-(9 / 10 : ℝ))) * ∑ p ∈ range (Y X + 1), v X p ^ 2) * K) with hg
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 := (tendsto_log_mul_rpow_neg (r := 2 / 5) (by norm_num)).const_mul
      (|C₀| * (2 * 4 ^ k))
    have h2 := (tendsto_sum_sq_div hmax hvar).add
      (((tendsto_log_mul_rpow_neg (r := 9 / 10) (by norm_num)).const_mul C₀).mul hvar)
    have h3 := ((Real.continuous_sqrt.tendsto _).comp h2).mul_const K
    have h4 := h1.add (h3.const_mul (k : ℝ))
    simp only [mul_zero, zero_mul, Real.sqrt_zero, add_zero] at h4
    exact h4
  refine squeeze_zero' (Eventually.of_forall fun X => abs_nonneg _) ?_ hlim
  filter_upwards [hw, eventually_ge_atTop (1 : ℝ), hY (2 * k), hmax 1 one_pos,
    hvar.eventually_lt_const (lt_add_one σ2)] with X hwX hX hYX h1 hs
  refine (moment_diff_le k hwX hX (av Y v X) (av_prime hv X)).trans (add_le_add ?_ ?_)
  · refine nonsq_term_le hX _ (fun q => h1 q) ?_
    exact natCast_succ_pow_le hX hYX
  · refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg k)
    · apply Real.sqrt_le_sqrt
      have := div_term_le hwX (av Y v X) (av_prime hv X)
      rwa [sum_sq_div_av, sum_sq_av] at this
    · apply Real.sqrt_le_sqrt
      refine (mE_pow_le (fun q => |av Y v X q|) (k - 1) 1 one_pos).trans ?_
      have hsum : ∑ q : Fin (Y X + 1), |av Y v X q| ^ 2 = ∑ p ∈ range (Y X + 1), v X p ^ 2 := by
        simp only [sq_abs]; exact sum_sq_av X
      rw [hsum]
      gcongr

/-- **The model's characteristic function converges to the Gaussian one.** -/
lemma tendsto_prod_cos (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p : ℕ, |v X p| ≤ ε)
    (hvar : Tendsto (fun X : ℝ => ∑ p ∈ range (Y X + 1), v X p ^ (2 : ℕ)) atTop (𝓝 σ2))
    (t : ℝ) :
    Tendsto (fun X : ℝ => ∏ q : Fin (Y X + 1), Real.cos (t * av Y v X q)) atTop
      (𝓝 (Real.exp (-(t ^ 2 * σ2 / 2)))) := by
  have hexp : Tendsto (fun X : ℝ => Real.exp (-(t ^ 2 * (∑ q : Fin (Y X + 1), av Y v X q ^ 2) / 2)))
      atTop (𝓝 (Real.exp (-(t ^ 2 * σ2 / 2)))) := by
    simp_rw [sum_sq_av]
    exact (Real.continuous_exp.tendsto _).comp (((hvar.const_mul (t ^ 2)).div_const 2).neg)
  have hdiff : Tendsto (fun X : ℝ => ∏ q : Fin (Y X + 1), Real.cos (t * av Y v X q) -
      Real.exp (-(t ^ 2 * (∑ q : Fin (Y X + 1), av Y v X q ^ 2) / 2))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min (min 1 (1 / (|t| + 1))) (ε / (2 * (t ^ 4 + 1) * (|σ2| + 1))) with hδ
    have hδ0 : 0 < δ := lt_min (lt_min one_pos (by positivity)) (by positivity)
    have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hδt : δ ≤ 1 / (|t| + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have hδε : δ ≤ ε / (2 * (t ^ 4 + 1) * (|σ2| + 1)) := min_le_right _ _
    filter_upwards [hmax δ hδ0, hvar.eventually_lt_const (lt_add_one σ2)] with X hX hs
    rw [Real.dist_eq, sub_zero]
    have htM : |t| * δ ≤ 1 := by
      calc |t| * δ ≤ (|t| + 1) * (1 / (|t| + 1)) := by gcongr; linarith
        _ = 1 := by field_simp
    refine (abs_prod_cos_sub_le (av Y v X) t δ (fun q => hX q) htM).trans_lt ?_
    rw [sum_sq_av]
    have hs0 : 0 ≤ ∑ p ∈ range (Y X + 1), v X p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hσ : σ2 + 1 ≤ |σ2| + 1 := by linarith [le_abs_self σ2]
    calc t ^ 4 * δ ^ 2 * ∑ p ∈ range (Y X + 1), v X p ^ 2
        ≤ (t ^ 4 + 1) * δ * (|σ2| + 1) := by
          have h1 : δ ^ 2 ≤ δ := by nlinarith
          have h2 : t ^ 4 ≤ t ^ 4 + 1 := by linarith
          have h3 : ∑ p ∈ range (Y X + 1), v X p ^ 2 ≤ |σ2| + 1 := by linarith
          have h4 : 0 ≤ t ^ 4 := by positivity
          calc t ^ 4 * δ ^ 2 * ∑ p ∈ range (Y X + 1), v X p ^ 2
              ≤ (t ^ 4 + 1) * δ * (∑ p ∈ range (Y X + 1), v X p ^ 2) := by gcongr
            _ ≤ (t ^ 4 + 1) * δ * (|σ2| + 1) := by gcongr
      _ ≤ (t ^ 4 + 1) * (ε / (2 * (t ^ 4 + 1) * (|σ2| + 1))) * (|σ2| + 1) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have := hdiff.add hexp
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- **The characteristic functions under the weights converge to the Gaussian one.** -/
theorem tendsto_wcharfun (hw : ∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X))
    (hv : ∀ (X : ℝ) (p : ℕ), (¬ p.Prime ∨ Y X < p) → v X p = 0)
    (hY : ∀ r : ℕ, ∀ᶠ X in atTop, (Y X : ℝ) ^ r ≤ X ^ (1 / 2 : ℝ))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p : ℕ, |v X p| ≤ ε)
    (hvar : Tendsto (fun X : ℝ => ∑ p ∈ range (Y X + 1), v X p ^ (2 : ℕ)) atTop (𝓝 σ2))
    (t : ℝ) :
    Tendsto (fun X : ℝ => ∑ D ∈ auxRange X, (w X D : ℂ) *
        Complex.exp ((t : ℂ) * (wS (Y X + 1) (av Y v X) D : ℂ) * I)) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set l : ℝ := 2 * |t| + 1 with hl_def
  have hl : 0 < l := by positivity
  set K : ℝ := Real.exp (l ^ 2 * (σ2 + 1) / 2) with hK
  set r : ℝ := (|t| / l) ^ 2 with hr_def
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    have h1 : |t| / l < 1 := by rw [div_lt_one hl]; linarith [abs_nonneg t]
    have h0 : 0 ≤ |t| / l := div_nonneg (abs_nonneg t) hl.le
    rw [hr_def]; nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 * r ^ m * K < ε / 3 := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul 4).mul_const K
    simp only [mul_zero, zero_mul] at h
    exact (h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  have hsum : Tendsto (fun X : ℝ => ∑ k ∈ range (2 * m + 1),
      |t| ^ k / (k ! : ℝ) * momDiff X (w X) (Y X + 1) (av Y v X) k) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range (2 * m + 1)) fun k _ =>
      (tendsto_momDiff hw hv hY hmax hvar k).const_mul (|t| ^ k / (k ! : ℝ))
    simpa using this
  have hcos := Metric.tendsto_nhds.1 (tendsto_prod_cos hmax hvar t) (ε / 3) (by positivity)
  filter_upwards [hw, hsum.eventually_lt_const (by positivity : (0 : ℝ) < ε / 3), hcos,
    hvar.eventually_lt_const (lt_add_one σ2)] with X hwX h1 h2 hs
  have hcd := charfun_diff_le hwX (av Y v X) t m l hl
  rw [dist_eq_norm]
  have hexpK : Real.exp (l ^ 2 * (∑ q : Fin (Y X + 1), av Y v X q ^ 2) / 2) ≤ K := by
    rw [sum_sq_av, hK]
    apply Real.exp_le_exp.2
    gcongr
  have hpow : (|t| / l) ^ (2 * m) = r ^ m := by rw [pow_mul]
  have h2' : ‖(∏ q : Fin (Y X + 1), ((Real.cos (t * av Y v X q) : ℝ) : ℂ)) -
      ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖ < ε / 3 := by
    rw [← Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rwa [Real.dist_eq] at h2
  have hK0 : 0 ≤ 4 * r ^ m := by positivity
  calc ‖∑ D ∈ auxRange X, (w X D : ℂ) *
        Complex.exp ((t : ℂ) * (wS (Y X + 1) (av Y v X) D : ℂ) * I) -
        ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖
      ≤ ‖∑ D ∈ auxRange X, (w X D : ℂ) *
          Complex.exp ((t : ℂ) * (wS (Y X + 1) (av Y v X) D : ℂ) * I) -
          ∏ q : Fin (Y X + 1), ((Real.cos (t * av Y v X q) : ℝ) : ℂ)‖ +
        ‖(∏ q : Fin (Y X + 1), ((Real.cos (t * av Y v X q) : ℝ) : ℂ)) -
          ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < (ε / 3 + ε / 3) + ε / 3 := by
        refine add_lt_add_of_le_of_lt (hcd.trans ?_) h2'
        rw [hpow]
        refine add_le_add h1.le ?_
        calc 4 * r ^ m * Real.exp (l ^ 2 * (∑ q : Fin (Y X + 1), av Y v X q ^ 2) / 2)
            ≤ 4 * r ^ m * K := mul_le_mul_of_nonneg_left hexpK hK0
          _ ≤ ε / 3 := hm.le
    _ = ε := by ring

end Limits

/-! ## The auxiliary measure and the conclusion -/

lemma charFun_map_auxProb {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w) (S : ℤ → ℝ)
    (t : ℝ) :
    charFun ((auxProb w X).map S) t =
      ∑ D ∈ auxRange X, (w D : ℂ) * Complex.exp ((t : ℂ) * (S D : ℂ) * I) := by
  have hc : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * I) := by fun_prop
  rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable hc.aestronglyMeasurable]
  have hP : auxProb w X = ∑ D ∈ auxRange X, ENNReal.ofReal (w D) • Measure.dirac D := by
    rw [auxProb, ite_eq_left ⟨hw.1, hw.2.2.1⟩]
  rw [hP, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun D _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw.1 D), Complex.real_smul]
  · intro D _
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

end

end CharSumCLT

open CharSumCLT Filter Topology MeasureTheory ProbabilityTheory Complex in
/-- **Round 3a, `CharSumCLT`.** The central limit theorem for `∑_p v_p χ_D(p)` under weights
satisfying (4.1) for large `X`: convergence in distribution to `N(0, σ²)`, including `σ = 0`. -/
theorem charSumCLT : CharSumCLT := by
  intro C₀ σ2 w Y v hw hv hY hmax hvar
  have hσ := sigma_nonneg hvar
  have hS : ∀ (X : ℝ) (D : ℤ), ∑ p ∈ Finset.range (Y X + 1), v X p * (kronecker D p : ℝ) =
      wS (Y X + 1) (av Y v X) D := fun X D =>
    (Fin.sum_univ_eq_sum_range (fun p : ℕ => v X p * (kronecker D p : ℝ)) _).symm
  refine ⟨fun X => Measurable.of_discrete.aemeasurable, aemeasurable_id', ?_⟩
  apply tendsto_of_seq_tendsto
  intro x hx
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  show Tendsto (fun n : ℕ => charFun ((auxProb (w (x n)) (x n)).map
      (fun D : ℤ => ∑ p ∈ Finset.range (Y (x n) + 1), v (x n) p * (kronecker D p : ℝ))) t) atTop
    (𝓝 (charFun ((gaussianReal 0 σ2.toNNReal).map (fun y : ℝ => y)) t))
  have hlim : charFun ((gaussianReal 0 σ2.toNNReal).map (fun y : ℝ => y)) t =
      ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ) := by
    rw [Measure.map_id', charFun_gaussianReal, Real.coe_toNNReal _ hσ]
    push_cast
    ring_nf
  rw [hlim]
  have key := tendsto_wcharfun hw hv hY hmax hvar t
  have hev : ∀ᶠ X in atTop, ∑ D ∈ auxRange X, (w X D : ℂ) *
        Complex.exp ((t : ℂ) * (wS (Y X + 1) (av Y v X) D : ℂ) * I) =
      charFun ((auxProb (w X) X).map
        (fun D : ℤ => ∑ p ∈ Finset.range (Y X + 1), v X p * (kronecker D p : ℝ))) t := by
    filter_upwards [hw] with X hwX
    rw [charFun_map_auxProb hwX]
    simp only [hS]
  exact (key.congr' hev).comp hx

end LocalSigns
