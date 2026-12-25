import LocalSigns.Interfaces

/-!
# Mean square estimates under an auxiliary measure (§4.2–§4.3 of the paper)

Proved here, from the bounds packaged in `IsAuxMeasure` only:

* `lemma_4_2 : Lemma_4_2` (Lemma 4.2, both conjuncts);
* `proposition_4_3 : Proposition_4_3` (Proposition 4.3).

Route. The mean square is expanded into pairs `(m, n)` (`meanSquare_le`). Pairs with nonsquare
product are bounded by (4.1) and `∑_{n ≤ V} d_J(n)/n ≤ (1 + log V)^J`; pairs with square product
are majorized by the multiplicative function `k ↦ (F * F)(k²)` and an Euler product over the
primes `p ≤ V` (`euler_le`, via mathlib's `EulerProduct`). The prime sums are derived from
Chebyshev's bound `θ(n) ≤ n log 4` by Abel summation (`sum_log_div_le`) and a dyadic telescoping
in the exponent (`sum_exp_sub_le`): `∑_{p ≤ N} 1/p ≤ 30 (1 + log L)` for `N ≤ e^L`
(`sum_inv_prime_le`), and the bound (4.9) `∑_p min(1, a|t| log p)/p^{1+2a} ≤ 14 + 3 log(2+|t|)`
(`sum_min_le`). For Proposition 4.3, `|λ(p^ℓ)|, |ρ(p^ℓ)| ≤ d_{H+1}(p^ℓ)` come from the recursion
(2.1) (`rec_bound`; for `ρ` through formal power series, `inv_rec`), the Dirichlet inverse is
shown multiplicative (`dirInv_isMult`), `c_t(p)`, `c_t(p²)` are computed as in (4.8), and the
range `Y < n ≤ Y²` is handled by Lemma 4.2 with (4.5) (`cutoff_asymp`).

The constants of `IsAuxMeasure` are only used through (4.1); the relations (2.2) are not used.
-/

namespace LocalSigns

noncomputable section

open Real Filter Topology Asymptotics Finset Classical

/-! ## The Kronecker symbol -/

lemma kronecker_zero_right (D : ℤ) : kronecker D 0 = 0 := by simp [kronecker]

lemma kronecker_mul (D : ℤ) (m n : ℕ) :
    kronecker D (m * n) = kronecker D m * kronecker D n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kronecker]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [kronecker]
  have hm' : m ≠ 0 := hm.ne'
  have hn' : n ≠ 0 := hn.ne'
  simp only [kronecker, mul_ne_zero hm' hn', hm', hn', ite_false]
  rw [Nat.ordCompl_mul, Nat.factorization_mul hm' hn', Finsupp.add_apply, pow_add,
    jacobiSym.mul_right' _ (Nat.ordCompl_pos 2 hm').ne' (Nat.ordCompl_pos 2 hn').ne']
  ring

lemma kronecker_abs_le_one (D : ℤ) (n : ℕ) : |kronecker D n| ≤ 1 := by
  by_cases h0 : n = 0
  · simp [kronecker, h0]
  simp only [kronecker, h0, ite_false]
  have h1 : |(if Even D then 0 else ZMod.χ₈ (D : ZMod 8))| ≤ 1 := by
    by_cases hD : Even D
    · simp [hD]
    · simp only [hD, ite_false]
      rcases ZMod.isQuadratic_χ₈ (D : ZMod 8) with h | h | h <;> simp [h]
  generalize (if Even D then 0 else ZMod.χ₈ (D : ZMod 8)) = c at h1
  have h2 : |jacobiSym D (n / 2 ^ n.factorization 2)| ≤ 1 := by
    rcases jacobiSym.trichotomy D (n / 2 ^ n.factorization 2) with h | h | h <;> simp [h]
  rw [abs_mul, abs_pow]
  calc |c| ^ n.factorization 2 * |jacobiSym D (n / 2 ^ n.factorization 2)| ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ (abs_nonneg _) h1) h2 (abs_nonneg _) zero_le_one
    _ = 1 := by norm_num

lemma kronecker_norm_le_one (D : ℤ) (n : ℕ) : ‖((kronecker D n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast kronecker_abs_le_one D n

/-! ## Divisor functions -/

lemma divisorFn_succ (J n : ℕ) : divisorFn (J + 1) n = ∑ d ∈ n.divisors, divisorFn J d := by
  rw [divisorFn, pow_succ, ArithmeticFunction.mul_zeta_apply]; rfl

lemma divisorFn_isMult (J : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ J).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

lemma divisorFn_zero_right (J : ℕ) : divisorFn J 0 = 0 := by simp [divisorFn]

lemma divisorFn_prime_pow_le (J : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    divisorFn J (p ^ r) ≤ (r + 1) ^ J := by
  induction J generalizing r with
  | zero =>
    simp only [divisorFn, pow_zero, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  | succ J ih =>
    rw [divisorFn_succ, Nat.sum_divisors_prime_pow hp]
    calc ∑ i ∈ range (r + 1), divisorFn J (p ^ i) ≤ ∑ _i ∈ range (r + 1), (r + 1) ^ J := by
          apply sum_le_sum
          intro i hi
          exact (ih i).trans (Nat.pow_le_pow_left (by simp at hi; omega) _)
      _ = (r + 1) ^ (J + 1) := by simp [pow_succ]; ring

lemma divisorFn_prime_pow (h : ℕ) {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    divisorFn (h + 1) (p ^ ℓ) = (h + ℓ).choose h := by
  induction h generalizing ℓ with
  | zero => simp [divisorFn, ArithmeticFunction.zeta_apply, hp.ne_zero]
  | succ h ih =>
    rw [divisorFn_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [show ∑ i ∈ range (ℓ + 1), (h + i).choose h = ∑ i ∈ range (ℓ + 1), (i + h).choose h by
      simp_rw [add_comm h], Nat.sum_range_add_choose]
    congr 1
    ring

/-- Reindexing a double sum over divisor pairs. -/
lemma sum_dA_le_sum_prod (V : ℕ) (g : ℕ × ℕ → ℝ) (hg : ∀ x : ℕ × ℕ, 0 ≤ g x) :
    ∑ n ∈ Icc 1 V, ∑ x ∈ n.divisorsAntidiagonal, g x ≤ ∑ x ∈ Icc 1 V ×ˢ Icc 1 V, g x := by
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [mem_biUnion, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨n, ⟨hn1, hnV⟩, hxn, -⟩ := hx
      have h1 : 0 < x.1 := Nat.pos_of_ne_zero (by rintro h; simp [h] at hxn; omega)
      have h2 : 0 < x.2 := Nat.pos_of_ne_zero (by rintro h; simp [h] at hxn; omega)
      simp only [mem_product, mem_Icc]
      refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
      · calc x.1 ≤ x.1 * x.2 := Nat.le_mul_of_pos_right _ h2
          _ ≤ V := hxn ▸ hnV
      · calc x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ h1
          _ ≤ V := hxn ▸ hnV
    · intro x _ _; exact hg x
  · intro n _ m _ hnm
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Nat.mem_divisorsAntidiagonal] at hx hx'
    exact hnm (hx.1.symm.trans hx'.1)

lemma sum_divisorFn_div_le (J V : ℕ) :
    ∑ n ∈ Icc 1 V, (divisorFn J n : ℝ) / n ≤ (1 + Real.log V) ^ J := by
  induction J with
  | zero =>
    simp only [divisorFn, pow_zero, ArithmeticFunction.one_apply]
    calc ∑ n ∈ Icc 1 V, ((if n = 1 then 1 else 0 : ℕ) : ℝ) / n
        = ∑ n ∈ Icc 1 V, if n = 1 then (1 : ℝ) else 0 := by
          apply sum_congr rfl; intro n _; split_ifs with h <;> simp [h]
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  | succ J ih =>
    have hlog : 0 ≤ 1 + Real.log V := by
      rcases Nat.eq_zero_or_pos V with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ V := by exact_mod_cast h
        linarith [Real.log_nonneg this]
    have hH : ∑ e ∈ Icc 1 V, (1 : ℝ) / e ≤ 1 + Real.log V := by
      have := harmonic_le_one_add_log V
      rw [harmonic_eq_sum_Icc] at this
      push_cast at this
      simpa [one_div] using this
    calc ∑ n ∈ Icc 1 V, (divisorFn (J + 1) n : ℝ) / n
        = ∑ n ∈ Icc 1 V, ∑ x ∈ n.divisorsAntidiagonal,
            ((divisorFn J x.1 : ℝ) / x.1) * (1 / x.2) := by
          apply sum_congr rfl
          intro n hn
          have hn0 : n ≠ 0 := by simp at hn; omega
          rw [divisorFn_succ, Nat.sum_divisorsAntidiagonal
            (fun a b => ((divisorFn J a : ℝ) / a) * (1 / b))]
          push_cast
          rw [Finset.sum_div]
          apply sum_congr rfl
          intro d hd
          have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
          have hd0 : (d : ℝ) ≠ 0 := by
            have := Nat.pos_of_mem_divisors hd; positivity
          have hq : ((n / d : ℕ) : ℝ) = (n : ℝ) / d := Nat.cast_div hdn hd0
          rw [hq]
          field_simp
      _ ≤ ∑ x ∈ Icc 1 V ×ˢ Icc 1 V, ((divisorFn J x.1 : ℝ) / x.1) * (1 / x.2) :=
          sum_dA_le_sum_prod V _ (fun x => by positivity)
      _ = (∑ d ∈ Icc 1 V, (divisorFn J d : ℝ) / d) * ∑ e ∈ Icc 1 V, (1 : ℝ) / e := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (1 + Real.log V) ^ J * (1 + Real.log V) := by
          apply mul_le_mul ih hH (sum_nonneg fun _ _ => by positivity) (pow_nonneg hlog _)
      _ = (1 + Real.log V) ^ (J + 1) := by ring


/-! ## Chebyshev and Mertens type bounds -/

lemma theta_le (N : ℕ) : ∑ p ∈ Nat.primesLE N, Real.log p ≤ Real.log 4 * N := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)

lemma primesLE_succ (N : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), g p =
      ∑ p ∈ Nat.primesLE N, g p + if (N + 1).Prime then g (N + 1) else 0 := by
  simp only [Nat.primesLE, Nat.primesBelow]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]; ring
  · simp

/-- Abel summation against `θ(n) ≤ n log 4` for a nonincreasing weight. -/
lemma abel_primes (f : ℕ → ℝ) (hf0 : ∀ n : ℕ, 0 ≤ f n)
    (hanti : ∀ n : ℕ, 1 ≤ n → f (n + 1) ≤ f n) (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p * f p ≤ Real.log 4 * ∑ n ∈ Icc 1 N, f n := by
  have key : ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, Real.log p * f p +
      (Real.log 4 * N - ∑ p ∈ Nat.primesLE N, Real.log p) * f N ≤
        Real.log 4 * ∑ n ∈ Icc 1 N, f n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [primesLE_succ, primesLE_succ, Finset.sum_Icc_succ_top (by omega)]
      have hcoef : (Real.log 4 * N - ∑ p ∈ Nat.primesLE N, Real.log p) * f (N + 1) ≤
          (Real.log 4 * N - ∑ p ∈ Nat.primesLE N, Real.log p) * f N := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · exact mul_le_mul_of_nonneg_left (hanti N hN) (by linarith [theta_le N])
      push_cast
      split_ifs with hp
      · nlinarith
      · nlinarith
  have hθ := theta_le N
  have := key N
  nlinarith [hf0 N]

lemma sum_exp_div_le (σ : ℝ) (hσ : 0 < σ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, Real.exp (-(σ * Real.log n)) / n ≤ 1 + 1 / σ := by
  have key : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Icc 1 N, Real.exp (-(σ * Real.log n)) / n ≤
      1 + (1 - Real.exp (-(σ * Real.log N))) / σ := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      set A := Real.exp (-(σ * Real.log ((N + 1 : ℕ) : ℝ)))
      set B := Real.exp (-(σ * Real.log (N : ℝ)))
      have hlog : 1 / ((N : ℝ) + 1) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log N := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N / (N + 1) by positivity)
        rw [Real.log_div hN'.ne' (by positivity)] at h1
        push_cast
        have : (N : ℝ) / (N + 1) - 1 = -(1 / (N + 1)) := by field_simp; ring
        linarith
      have hBA : B = A * Real.exp (σ * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log N)) := by
        simp only [A, B, ← Real.exp_add]; ring_nf
      have hstep : A / ((N + 1 : ℕ) : ℝ) ≤ (B - A) / σ := by
        have hexp := Real.add_one_le_exp (σ * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log N))
        have hA : 0 < A := Real.exp_pos _
        rw [le_div_iff₀ hσ]
        have : B - A ≥ A * (σ * (1 / ((N : ℝ) + 1))) := by
          rw [hBA]; nlinarith [mul_le_mul_of_nonneg_left hlog hσ.le]
        push_cast
        calc A / ((N : ℝ) + 1) * σ = A * (σ * (1 / ((N : ℝ) + 1))) := by ring
          _ ≤ B - A := this
      calc ∑ n ∈ Icc 1 N, Real.exp (-(σ * Real.log n)) / n + A / ((N + 1 : ℕ) : ℝ)
          ≤ 1 + (1 - B) / σ + (B - A) / σ := add_le_add ih hstep
        _ = 1 + (1 - A) / σ := by ring
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  · have := key N hN
    have hpos : 0 ≤ Real.exp (-(σ * Real.log N)) / σ := by positivity
    calc _ ≤ 1 + (1 - Real.exp (-(σ * Real.log N))) / σ := this
      _ ≤ 1 + 1 / σ := by rw [sub_div]; linarith

/-- `∑_{p ≤ N} log p / p^{1+σ} ≤ log 4 · (1 + 1/σ)`. -/
lemma sum_log_div_le (σ : ℝ) (hσ : 0 < σ) (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p * (Real.exp (-(σ * Real.log p)) / p) ≤
      Real.log 4 * (1 + 1 / σ) := by
  have hab := abel_primes (fun n => Real.exp (-(σ * Real.log n)) / n) (fun n => by positivity)
    (fun n hn => by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      push_cast
      apply div_le_div₀ (Real.exp_pos _).le _ hn' (by linarith)
      apply Real.exp_le_exp.mpr
      have : Real.log n ≤ Real.log (n + 1) := Real.log_le_log hn' (by linarith)
      nlinarith) N
  calc _ ≤ _ := hab
    _ ≤ Real.log 4 * (1 + 1 / σ) := by
      apply mul_le_mul_of_nonneg_left (sum_exp_div_le σ hσ N) (Real.log_nonneg (by norm_num))

lemma exp_sub_exp_two_le (x : ℝ) : Real.exp (-x) - Real.exp (-(2 * x)) ≤ x * Real.exp (-x) := by
  have h1 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (-x)
  have h3 := Real.exp_pos (-x)
  rw [h1]; nlinarith

/-- The dyadic telescoping in the exponent. -/
lemma sum_exp_sub_le (σ : ℝ) (hσ : 0 < σ) (N k : ℕ) :
    ∑ p ∈ Nat.primesLE N, (Real.exp (-(σ * Real.log p)) - Real.exp (-(2 ^ k * σ * Real.log p))) / p
      ≤ Real.log 4 * (k + 2 ^ k * σ) := by
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    have hσk : 0 < 2 ^ k * σ := by positivity
    have hstep : ∑ p ∈ Nat.primesLE N, (Real.exp (-(2 ^ k * σ * Real.log p)) -
        Real.exp (-(2 ^ (k + 1) * σ * Real.log p))) / p ≤ Real.log 4 * (2 ^ k * σ + 1) := by
      calc _ ≤ ∑ p ∈ Nat.primesLE N, (2 ^ k * σ) *
            (Real.log p * (Real.exp (-(2 ^ k * σ * Real.log p)) / p)) := by
            apply sum_le_sum
            intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
            have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
            have := exp_sub_exp_two_le (2 ^ k * σ * Real.log p)
            rw [show 2 * (2 ^ k * σ * Real.log p) = 2 ^ (k + 1) * σ * Real.log p by ring] at this
            rw [div_le_iff₀ (by linarith)]
            calc _ ≤ 2 ^ k * σ * Real.log p * Real.exp (-(2 ^ k * σ * Real.log p)) := this
              _ = _ := by field_simp
        _ = (2 ^ k * σ) * ∑ p ∈ Nat.primesLE N,
            Real.log p * (Real.exp (-(2 ^ k * σ * Real.log p)) / p) := by rw [Finset.mul_sum]
        _ ≤ (2 ^ k * σ) * (Real.log 4 * (1 + 1 / (2 ^ k * σ))) :=
            mul_le_mul_of_nonneg_left (sum_log_div_le _ hσk N) hσk.le
        _ = Real.log 4 * (2 ^ k * σ + 1) := by field_simp
    calc _ = ∑ p ∈ Nat.primesLE N, (Real.exp (-(σ * Real.log p)) -
          Real.exp (-(2 ^ k * σ * Real.log p))) / p +
        ∑ p ∈ Nat.primesLE N, (Real.exp (-(2 ^ k * σ * Real.log p)) -
          Real.exp (-(2 ^ (k + 1) * σ * Real.log p))) / p := by
          rw [← Finset.sum_add_distrib]; apply sum_congr rfl; intro p _; ring
      _ ≤ Real.log 4 * (k + 2 ^ k * σ) + Real.log 4 * (2 ^ k * σ + 1) := add_le_add ih hstep
      _ = Real.log 4 * ((k + 1 : ℕ) + 2 ^ (k + 1) * σ) := by push_cast; ring

/-- `∑_{p ≤ N} 1/p^{1+σ} ≤ 2(1 + 1/σ)`. -/
lemma sum_exp_div_prime_le (σ : ℝ) (hσ : 0 < σ) (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.exp (-(σ * Real.log p)) / p ≤ 2 * (1 + 1 / σ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := sum_log_div_le σ hσ N
  calc _ ≤ ∑ p ∈ Nat.primesLE N, (Real.log p * (Real.exp (-(σ * Real.log p)) / p)) / Real.log 2 := by
        apply sum_le_sum; intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
        rw [le_div_iff₀ hl2]
        have : 0 ≤ Real.exp (-(σ * Real.log p)) / p := by positivity
        nlinarith
    _ = (∑ p ∈ Nat.primesLE N, Real.log p * (Real.exp (-(σ * Real.log p)) / p)) / Real.log 2 := by
        rw [Finset.sum_div]
    _ ≤ (Real.log 4 * (1 + 1 / σ)) / Real.log 2 := div_le_div_of_nonneg_right this hl2.le
    _ = 2 * (1 + 1 / σ) := by rw [h4]; field_simp

/-- Mertens type bound: `∑_{p ≤ N} 1/p ≤ c (1 + log L)` when `N ≤ e^L`, `L ≥ 1`. -/
lemma sum_inv_prime_le (L : ℝ) (hL : 1 ≤ L) (N : ℕ) (hN : (N : ℝ) ≤ Real.exp L) :
    ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p ≤ 30 * (1 + Real.log L) := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hL (by norm_num : (1 : ℝ) < 2)
  set k := n + 1
  have hLpos : 0 < L := by linarith
  set σ := 1 / L
  have hσ : 0 < σ := by positivity
  have hk1 : 1 ≤ 2 ^ k * σ := by
    simp only [σ]; rw [mul_one_div, le_div_iff₀ hLpos]; linarith
  have hk2 : 2 ^ k * σ ≤ 2 := by
    simp only [σ, k, pow_succ]; rw [mul_one_div, div_le_iff₀ hLpos]; linarith
  have hkL : (k : ℝ) ≤ 1 + Real.log L / Real.log 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : (n : ℝ) * Real.log 2 ≤ Real.log L := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hn1
    simp only [k]; push_cast
    have := (le_div_iff₀ hl2).mpr this
    linarith
  have hrankin : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p ≤
      Real.exp 1 * ∑ p ∈ Nat.primesLE N, Real.exp (-(σ * Real.log p)) / p := by
    rw [Finset.mul_sum]; apply sum_le_sum; intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hpN : (p : ℝ) ≤ N := by exact_mod_cast Nat.le_of_mem_primesLE hp
    have hlp : Real.log p ≤ L := by
      rw [← Real.log_exp L]; exact Real.log_le_log (by linarith) (hpN.trans hN)
    have : σ * Real.log p ≤ 1 := by
      simp only [σ]; rw [one_div_mul_eq_div, div_le_one hLpos]; exact hlp
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-(σ * Real.log p)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hexp (by linarith)
  have htele := sum_exp_sub_le σ hσ N k
  have htail := sum_exp_div_prime_le (2 ^ k * σ) (by positivity) N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.exp (-(σ * Real.log p)) / p =
      ∑ p ∈ Nat.primesLE N, (Real.exp (-(σ * Real.log p)) - Real.exp (-(2 ^ k * σ * Real.log p))) / p +
      ∑ p ∈ Nat.primesLE N, Real.exp (-(2 ^ k * σ * Real.log p)) / p := by
    rw [← Finset.sum_add_distrib]; apply sum_congr rfl; intro p _; ring
  have hl4 : Real.log 4 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have htail' : 2 * (1 + 1 / (2 ^ k * σ)) ≤ 4 := by
    have : 1 / (2 ^ k * σ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk1
    linarith
  have hS : ∑ p ∈ Nat.primesLE N, Real.exp (-(σ * Real.log p)) / p ≤
      2 * (k + 2) + 4 := by
    rw [hsplit]
    have h0 : 0 ≤ (k : ℝ) + 2 ^ k * σ := by positivity
    have : Real.log 4 * (k + 2 ^ k * σ) ≤ 2 * (k + 2) := by
      calc Real.log 4 * (k + 2 ^ k * σ) ≤ 2 * (k + 2 ^ k * σ) := mul_le_mul_of_nonneg_right hl4 h0
        _ ≤ 2 * (k + 2) := by linarith
    linarith
  have hkL' : (k : ℝ) ≤ 1 + 2 * Real.log L := by
    have : Real.log L / Real.log 2 ≤ 2 * Real.log L := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hSnn : 0 ≤ ∑ p ∈ Nat.primesLE N, Real.exp (-(σ * Real.log p)) / p :=
    sum_nonneg fun _ _ => by positivity
  calc _ ≤ Real.exp 1 * ∑ p ∈ Nat.primesLE N, Real.exp (-(σ * Real.log p)) / p := hrankin
    _ ≤ 3 * (2 * (k + 2) + 4) := mul_le_mul he hS hSnn (by norm_num)
    _ ≤ 30 * (1 + Real.log L) := by nlinarith


lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9; linarith

/-- The prime sum (4.9) of the manuscript: `∑_p min(1, a|t| log p) / p^{1+2a} ≪ 1 + log(2+|t|)`,
uniformly in `0 < a ≤ 1`. -/
lemma sum_min_le (a t : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, min 1 (a * |t| * Real.log p) * (Real.exp (-(2 * a * Real.log p)) / p)
      ≤ 14 + 3 * Real.log (2 + |t|) := by
  set τ := min (a * |t|) 2 with hτ
  have hτ0 : 0 ≤ τ := le_min (by positivity) (by norm_num)
  have hτ2 : τ ≤ 2 := min_le_right _ _
  have hτat : τ ≤ a * |t| := min_le_left _ _
  set σ := 2 * a with hσdef
  have hσ : 0 < σ := by positivity
  have hσ2 : σ ≤ 2 := by linarith
  -- choice of `k`
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k : ℕ, τ ≤ 2 ^ k * σ ∧ 2 ^ k * σ ≤ 4 ∧ (2 : ℝ) ^ k ≤ 2 + |t| := by
    by_cases hr : τ / σ ≤ 1
    · refine ⟨0, ?_, ?_, ?_⟩
      · simpa [div_le_one hσ] using hr
      · simp; linarith
      · simp; linarith [abs_nonneg t]
    · replace hr := not_le.mp hr
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hr.le (by norm_num : (1 : ℝ) < 2)
      refine ⟨n + 1, ?_, ?_, ?_⟩
      · rw [div_lt_iff₀ hσ] at hn2; linarith
      · rw [le_div_iff₀ hσ] at hn1; rw [pow_succ]; nlinarith
      · rw [pow_succ]
        have : τ / σ ≤ |t| / 2 := by
          rw [div_le_div_iff₀ hσ (by norm_num)]; simp only [σ]; nlinarith [abs_nonneg t]
        linarith [abs_nonneg t]
  have hσk : 0 < 2 ^ k * σ := by positivity
  have hterm : ∀ p ∈ Nat.primesLE N,
      min 1 (a * |t| * Real.log p) * (Real.exp (-(2 * a * Real.log p)) / p) ≤
        (Real.exp (-(σ * Real.log p)) - Real.exp (-(2 ^ k * σ * Real.log p))) / p +
          τ * (Real.log p * (Real.exp (-(2 ^ k * σ * Real.log p)) / p)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hmin : min 1 (a * |t| * Real.log p) ≤ min 1 (τ * Real.log p) := by
      by_cases hat : a * |t| ≤ 2
      · rw [show τ = a * |t| from min_eq_left hat]
      · replace hat := not_le.mp hat
        rw [show τ = 2 from min_eq_right hat.le]
        rw [min_eq_left (show (1 : ℝ) ≤ 2 * Real.log p by linarith)]
        exact min_le_left _ _
    have hm0 : 0 ≤ min 1 (τ * Real.log p) := le_min (by norm_num) (by nlinarith)
    have hE1 : Real.exp (-(2 ^ k * σ * Real.log p)) ≤ Real.exp (-(σ * Real.log p)) := by
      apply Real.exp_le_exp.mpr
      have : σ ≤ 2 ^ k * σ := le_mul_of_one_le_left hσ.le (one_le_pow₀ (by norm_num))
      nlinarith
    have hp0 : (0 : ℝ) < p := by linarith
    calc min 1 (a * |t| * Real.log p) * (Real.exp (-(2 * a * Real.log p)) / p)
        ≤ min 1 (τ * Real.log p) * (Real.exp (-(σ * Real.log p)) / p) :=
          mul_le_mul_of_nonneg_right hmin (by positivity)
      _ = min 1 (τ * Real.log p) *
            ((Real.exp (-(σ * Real.log p)) - Real.exp (-(2 ^ k * σ * Real.log p))) / p) +
          min 1 (τ * Real.log p) * (Real.exp (-(2 ^ k * σ * Real.log p)) / p) := by ring
      _ ≤ 1 * ((Real.exp (-(σ * Real.log p)) - Real.exp (-(2 ^ k * σ * Real.log p))) / p) +
          (τ * Real.log p) * (Real.exp (-(2 ^ k * σ * Real.log p)) / p) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (min_le_left _ _)
              (div_nonneg (by linarith) hp0.le)
          · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by ring
  have h1 := sum_exp_sub_le σ hσ N k
  have h2 := sum_log_div_le (2 ^ k * σ) hσk N
  have hl4 := log_four_le_two
  have hl4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hsum : ∑ p ∈ Nat.primesLE N,
      min 1 (a * |t| * Real.log p) * (Real.exp (-(2 * a * Real.log p)) / p) ≤
      Real.log 4 * (k + 2 ^ k * σ) + τ * (Real.log 4 * (1 + 1 / (2 ^ k * σ))) := by
    calc _ ≤ ∑ p ∈ Nat.primesLE N,
          ((Real.exp (-(σ * Real.log p)) - Real.exp (-(2 ^ k * σ * Real.log p))) / p +
          τ * (Real.log p * (Real.exp (-(2 ^ k * σ * Real.log p)) / p))) := sum_le_sum hterm
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hτ0)
  have hτσ : τ * (1 / (2 ^ k * σ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hσk]; exact hk1
  have hk : (k : ℝ) ≤ Real.log (2 + |t|) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hk3
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlt : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hk' : (k : ℝ) ≤ 3 / 2 * Real.log (2 + |t|) := by
    have : Real.log (2 + |t|) / Real.log 2 ≤ 3 / 2 * Real.log (2 + |t|) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hfin : Real.log 4 * (k + 2 ^ k * σ) + τ * (Real.log 4 * (1 + 1 / (2 ^ k * σ))) ≤
      2 * (k + 7) := by
    have e1 : Real.log 4 * (k + 2 ^ k * σ) ≤ 2 * (k + 4) := by
      have : (0 : ℝ) ≤ k + 2 ^ k * σ := by positivity
      nlinarith
    have e2 : τ * (Real.log 4 * (1 + 1 / (2 ^ k * σ))) ≤ 2 * 3 := by
      have : τ * (1 + 1 / (2 ^ k * σ)) ≤ 3 := by nlinarith
      have h0 : 0 ≤ τ * (1 + 1 / (2 ^ k * σ)) := by positivity
      calc τ * (Real.log 4 * (1 + 1 / (2 ^ k * σ))) = Real.log 4 * (τ * (1 + 1 / (2 ^ k * σ))) := by ring
        _ ≤ 2 * 3 := mul_le_mul hl4 this h0 (by norm_num)
    linarith
  linarith


/-! ## Euler products -/

lemma euler_le (g : ℕ → ℝ) (hg0 : ∀ n : ℕ, 0 ≤ g n) (hg1 : g 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n)
    (α : ℕ → ℝ) (hloc : ∀ p : ℕ, p.Prime → ∀ R : ℕ, ∑ r ∈ range R, g (p ^ r) ≤ 1 + α p)
    (V : ℕ) :
    ∑ k ∈ Icc 1 V, g k ≤ ∏ p ∈ Nat.primesLE V, (1 + α p) := by
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖g (p ^ n)‖) := by
    intro p hp
    simp_rw [Real.norm_of_nonneg (hg0 _)]
    exact summable_of_sum_range_le (fun n => hg0 _) (hloc p hp)
  obtain ⟨-, hHas⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hg1 hmul hsum (V + 1)
  have h1 : ∑ k ∈ Icc 1 V, g k ≤ ∏ p ∈ (V + 1).primesBelow, ∑' n : ℕ, g (p ^ n) := by
    rw [← Finset.sum_subtype_of_mem g (p := (· ∈ (V + 1).smoothNumbers))
      (fun x hx => Nat.mem_smoothNumbers_of_lt (by simp at hx; omega) (by simp at hx; omega))]
    exact sum_le_hasSum _ (fun i _ => hg0 _) hHas
  calc _ ≤ _ := h1
    _ ≤ ∏ p ∈ Nat.primesLE V, (1 + α p) := by
      apply Finset.prod_le_prod₀
      · intro p _; exact tsum_nonneg (fun n => hg0 _)
      · intro p hp
        exact Real.tsum_le_of_sum_range_le (fun n => hg0 _)
          (hloc p (Nat.prime_of_mem_primesBelow hp))

lemma prod_one_add_le_exp (s : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ p ∈ s, 0 ≤ α p) :
    ∏ p ∈ s, (1 + α p) ≤ Real.exp (∑ p ∈ s, α p) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun p hp => by linarith [hα p hp])
  intro p _; linarith [Real.add_one_le_exp (α p)]

/-! ## Tails of local factors -/

/-- `∑_r (2r+1)^M 2^{-r}`. -/
def tailConst (M : ℕ) : ℝ := ∑' r : ℕ, ((2 * r + 1 : ℝ)) ^ M * (1 / 2 : ℝ) ^ r

lemma tailConst_summable (M : ℕ) :
    Summable (fun r : ℕ => ((2 * r + 1 : ℝ)) ^ M * (1 / 2 : ℝ) ^ r) := by
  have hs : Summable (fun r : ℕ => (3 : ℝ) ^ M * ((r : ℝ) ^ M * (1 / 2 : ℝ) ^ r) + (1 / 2 : ℝ) ^ r) :=
    ((summable_pow_mul_geometric_of_norm_lt_one M (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_) hs
  have hb : ((2 * r + 1 : ℝ)) ^ M ≤ 3 ^ M * (r : ℝ) ^ M + 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      calc ((2 * r + 1 : ℝ)) ^ M ≤ (3 * r) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 3 ^ M * (r : ℝ) ^ M := by rw [mul_pow]
        _ ≤ _ := by linarith
  have := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ (1 / 2) ^ r)
  linarith

lemma tailConst_nonneg (M : ℕ) : 0 ≤ tailConst M := tsum_nonneg fun r => by positivity

lemma inv_pow_le (p : ℕ) (hp : 2 ≤ p) (j r : ℕ) (hjr : j ≤ r) :
    1 / (p : ℝ) ^ r ≤ (2 / p) ^ j * (1 / 2) ^ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjr
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have e1 : 1 / (p : ℝ) ^ (j + d) = (1 / p) ^ j * (1 / p) ^ d := by
    rw [pow_add, one_div_pow, one_div_pow, one_div_mul_one_div]
  have e2 : (2 / (p : ℝ)) ^ j * (1 / 2) ^ (j + d) = (1 / p) ^ j * (1 / 2) ^ d := by
    rw [pow_add, ← mul_assoc, ← mul_pow]; congr 2; field_simp
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith

lemma tail_le (M j : ℕ) {p : ℕ} (hp : 2 ≤ p) (R : ℕ) :
    ∑ r ∈ Ico j R, ((2 * r + 1 : ℝ)) ^ M / (p : ℝ) ^ r ≤ (2 / p) ^ j * tailConst M := by
  calc ∑ r ∈ Ico j R, ((2 * r + 1 : ℝ)) ^ M / (p : ℝ) ^ r
      ≤ ∑ r ∈ Ico j R, (2 / p) ^ j * (((2 * r + 1 : ℝ)) ^ M * (1 / 2 : ℝ) ^ r) := by
        apply sum_le_sum; intro r hr
        have hjr : j ≤ r := (Finset.mem_Ico.mp hr).1
        have := inv_pow_le p hp j r hjr
        rw [div_eq_mul_one_div]
        calc ((2 * r + 1 : ℝ)) ^ M * (1 / (p : ℝ) ^ r)
            ≤ ((2 * r + 1 : ℝ)) ^ M * ((2 / p) ^ j * (1 / 2) ^ r) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    _ = (2 / p) ^ j * ∑ r ∈ Ico j R, ((2 * r + 1 : ℝ)) ^ M * (1 / 2 : ℝ) ^ r := by
        rw [Finset.mul_sum]
    _ ≤ (2 / p) ^ j * tailConst M := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (tailConst_summable M).sum_le_tsum _ (fun r _ => by positivity)

/-! ## Real powers as arithmetic functions -/

/-- `n ↦ n^s` for `n ≥ 1` (real `s`), as an arithmetic function. -/
def rpowAF (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (n : ℝ) ^ s, by simp⟩

lemma rpowAF_apply (s : ℝ) {n : ℕ} (hn : n ≠ 0) : rpowAF s n = (n : ℝ) ^ s := by
  simp [rpowAF, hn]

lemma rpowAF_isMult (s : ℝ) : (rpowAF s).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [rpowAF], ?_⟩
  intro m n hm hn _
  rw [rpowAF_apply s (mul_ne_zero hm hn), rpowAF_apply s hm, rpowAF_apply s hn, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- `F₀(n) = d_J(n) n^{-1/2}`. -/
def F0 (J : ℕ) : ArithmeticFunction ℝ :=
  (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ J : ArithmeticFunction ℕ) :
    ArithmeticFunction ℝ).pmul (rpowAF (-(1 / 2)))

lemma F0_isMult (J : ℕ) : (F0 J).IsMultiplicative :=
  (divisorFn_isMult J).natCast.pmul (rpowAF_isMult _)

lemma F0_apply (J : ℕ) {n : ℕ} (hn : n ≠ 0) :
    F0 J n = (divisorFn J n : ℝ) / Real.sqrt n := by
  simp only [F0, ArithmeticFunction.pmul_apply, ArithmeticFunction.natCoe_apply, rpowAF_apply _ hn]
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _), divisorFn]; ring

lemma F0_nonneg (J n : ℕ) : 0 ≤ F0 J n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [F0_apply J hn.ne']; positivity

lemma conv_nonneg (F : ArithmeticFunction ℝ) (hF : ∀ n : ℕ, 0 ≤ F n) (n : ℕ) : 0 ≤ (F * F) n := by
  rw [ArithmeticFunction.mul_apply]; exact sum_nonneg fun x _ => mul_nonneg (hF _) (hF _)

lemma conv_mono (F G : ArithmeticFunction ℝ) (hF : ∀ n : ℕ, 0 ≤ F n) (hFG : ∀ n : ℕ, F n ≤ G n)
    (n : ℕ) : (F * F) n ≤ (G * G) n := by
  simp only [ArithmeticFunction.mul_apply]
  apply sum_le_sum; intro x _
  exact mul_le_mul (hFG _) (hFG _) (hF _) ((hF _).trans (hFG _))

lemma conv_prime_pow (F : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (F * F) (p ^ m) = ∑ i ∈ range (m + 1), F (p ^ i) * F (p ^ (m - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * F b),
    Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl; intro i hi
  rw [Nat.pow_div (by simp at hi; omega) hp.pos]

/-- The local factors of the square sums. -/
lemma F0_conv_sq_le (J : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (F0 J * F0 J) (p ^ (2 * r)) ≤ ((2 * r + 1 : ℝ)) ^ (2 * J + 1) / (p : ℝ) ^ r := by
  rw [conv_prime_pow _ hp]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  calc ∑ i ∈ range (2 * r + 1), F0 J (p ^ i) * F0 J (p ^ (2 * r - i))
      ≤ ∑ _i ∈ range (2 * r + 1), ((2 * r + 1 : ℝ)) ^ (2 * J) / (p : ℝ) ^ r := by
        apply sum_le_sum; intro i hi
        have hi' : i ≤ 2 * r := by simp at hi; omega
        rw [F0_apply J (pow_ne_zero _ hp.ne_zero), F0_apply J (pow_ne_zero _ hp.ne_zero)]
        have h1 : (divisorFn J (p ^ i) : ℝ) ≤ (2 * r + 1 : ℝ) ^ J := by
          have := divisorFn_prime_pow_le J hp i
          have h' : ((i + 1) ^ J : ℕ) ≤ (2 * r + 1) ^ J := Nat.pow_le_pow_left (by omega) _
          exact_mod_cast this.trans h'
        have h2 : (divisorFn J (p ^ (2 * r - i)) : ℝ) ≤ (2 * r + 1 : ℝ) ^ J := by
          have := divisorFn_prime_pow_le J hp (2 * r - i)
          have h' : ((2 * r - i + 1) ^ J : ℕ) ≤ (2 * r + 1) ^ J := Nat.pow_le_pow_left (by omega) _
          exact_mod_cast this.trans h'
        have hs : Real.sqrt ((p ^ i : ℕ) : ℝ) * Real.sqrt ((p ^ (2 * r - i) : ℕ) : ℝ) =
            (p : ℝ) ^ r := by
          rw [← Real.sqrt_mul (by positivity)]
          push_cast
          rw [← pow_add, show i + (2 * r - i) = 2 * r by omega, pow_mul, ← Real.sqrt_sq
            (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r)]
          congr 1; ring
        rw [div_mul_div_comm, hs, pow_mul]
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc (divisorFn J (p ^ i) : ℝ) * divisorFn J (p ^ (2 * r - i))
            ≤ (2 * r + 1 : ℝ) ^ J * (2 * r + 1 : ℝ) ^ J :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((2 * r + 1 : ℝ) ^ 2) ^ J := by rw [← mul_pow, sq]
          _ ≤ _ := by
            apply pow_le_pow_left₀ (by positivity)
            nlinarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
    _ = ((2 * r + 1 : ℝ)) ^ (2 * J + 1) / (p : ℝ) ^ r := by
        rw [sum_const, card_range, nsmul_eq_mul, pow_succ]; push_cast; ring

/-- `k ↦ (F * F)(k²)` is multiplicative. -/
lemma sqconv_mul (F : ArithmeticFunction ℝ) (hF : F.IsMultiplicative) {m n : ℕ}
    (hmn : Nat.Coprime m n) :
    (F * F) (m * n * (m * n)) = (F * F) (m * m) * (F * F) (n * n) := by
  rw [show m * n * (m * n) = m * m * (n * n) by ring]
  exact (hF.mul hF).map_mul_of_coprime (by simpa [sq] using Nat.Coprime.pow 2 2 hmn)

/-- Pairs with square product, grouped by the square root. -/
lemma sum_sq_le (V : ℕ) (f : ℕ × ℕ → ℝ) (hf : ∀ x : ℕ × ℕ, 0 ≤ f x) :
    ∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)), f (m, n) ≤
      ∑ k ∈ Icc 1 V, ∑ x ∈ (k * k).divisorsAntidiagonal, f x := by
  calc ∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)), f (m, n)
      = ∑ x ∈ (Icc 1 V ×ˢ Icc 1 V).filter (fun x : ℕ × ℕ => IsSquare (x.1 * x.2)), f x := by
        rw [Finset.sum_filter, Finset.sum_product]
        apply sum_congr rfl; intro m _; rw [Finset.sum_filter]
    _ ≤ ∑ x ∈ (Icc 1 V).biUnion (fun k : ℕ => (k * k).divisorsAntidiagonal), f x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
          obtain ⟨⟨⟨h1, h1V⟩, ⟨h2, h2V⟩⟩, ⟨r, hr⟩⟩ := hx
          have hprod : 1 ≤ x.1 * x.2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
          simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
          refine ⟨r, ⟨?_, ?_⟩, hr, by rw [← hr]; omega⟩
          · rcases Nat.eq_zero_or_pos r with h0 | h0
            · rw [h0] at hr; omega
            · exact h0
          · apply Nat.mul_self_le_mul_self_iff.mp
            rw [← hr]; exact Nat.mul_le_mul h1V h2V
        · intro x _ _; exact hf x
    _ = ∑ k ∈ Icc 1 V, ∑ x ∈ (k * k).divisorsAntidiagonal, f x := by
        rw [Finset.sum_biUnion]
        intro n _ m _ hnm
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Nat.mem_divisorsAntidiagonal] at hx hx'
        exact hnm (Nat.mul_self_inj.mp (hx.1.symm.trans hx'.1))

/-! ## Lemma 4.2 -/

/-- The weighted correlation `E χ_D(m) χ_D(n)`. -/
def Emn (X : ℝ) (w : ℤ → ℝ) (m n : ℕ) : ℂ :=
  ∑ D ∈ auxRange X, (w D : ℂ) * ((kronecker D m * kronecker D n : ℤ) : ℂ)

lemma Emn_eq (X : ℝ) (w : ℤ → ℝ) (m n : ℕ) :
    Emn X w m n = ((∑ D ∈ auxRange X, w D * (kronecker D (m * n) : ℝ) : ℝ) : ℂ) := by
  simp only [Emn, kronecker_mul]; push_cast; rfl

lemma Emn_norm_le_one (X C₀ : ℝ) (w : ℤ → ℝ) (hw : IsAuxMeasure X C₀ w) (m n : ℕ) :
    ‖Emn X w m n‖ ≤ 1 := by
  obtain ⟨hw0, -, hw1, -, -⟩ := hw
  calc ‖Emn X w m n‖ ≤ ∑ D ∈ auxRange X, ‖(w D : ℂ) * ((kronecker D m * kronecker D n : ℤ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ D ∈ auxRange X, w D := by
        apply sum_le_sum; intro D _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 D)]
        have : ‖((kronecker D m * kronecker D n : ℤ) : ℂ)‖ ≤ 1 := by
          rw [← kronecker_mul]; exact kronecker_norm_le_one D (m * n)
        calc w D * ‖((kronecker D m * kronecker D n : ℤ) : ℂ)‖ ≤ w D * 1 :=
              mul_le_mul_of_nonneg_left this (hw0 D)
          _ = w D := mul_one _
    _ = 1 := hw1

lemma Emn_nonsq_le (X C₀ : ℝ) (w : ℤ → ℝ) (hw : IsAuxMeasure X C₀ w) (hL : 0 ≤ Real.log X)
    (hX : 0 < X) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : ¬ IsSquare (m * n)) :
    ‖Emn X w m n‖ ≤ max C₀ 0 * ((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ)) := by
  obtain ⟨-, -, -, hw3, -⟩ := hw
  rw [Emn_eq, Complex.norm_real, Real.norm_eq_abs]
  have h := hw3 (m * n) (Nat.one_le_iff_ne_zero.mpr (by positivity)) hmn
  push_cast at h
  have : 0 ≤ ((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ)) := by positivity
  calc _ ≤ C₀ * ((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ)) := h
    _ ≤ max C₀ 0 * ((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ)) := by
        have e1 : C₀ * ((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ)) =
            C₀ * (((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ))) := by ring
        have e2 : max C₀ 0 * ((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ)) =
            max C₀ 0 * (((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ))) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

/-- Expansion of the mean square. -/
lemma meanSquare_expand (X : ℝ) (w : ℤ → ℝ) (V : ℕ) (c : ℕ → ℂ) :
    (∑ D ∈ auxRange X, w D * ‖∑ n ∈ Icc 1 V, c n * (kronecker D n : ℂ)‖ ^ 2) =
      (∑ m ∈ Icc 1 V, ∑ n ∈ Icc 1 V, c m * (starRingEnd ℂ) (c n) * Emn X w m n).re := by
  have key : ((∑ D ∈ auxRange X, w D * ‖∑ n ∈ Icc 1 V, c n * (kronecker D n : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 V, ∑ n ∈ Icc 1 V, c m * (starRingEnd ℂ) (c n) * Emn X w m n := by
    have h1 : ∀ D : ℤ, ((w D * ‖∑ n ∈ Icc 1 V, c n * (kronecker D n : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Icc 1 V, ∑ n ∈ Icc 1 V, c m * (starRingEnd ℂ) (c n) *
          ((w D : ℂ) * ((kronecker D m * kronecker D n : ℤ) : ℂ)) := by
      intro D
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum,
        Finset.mul_sum]
      apply sum_congr rfl; intro m _
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro n _
      simp only [map_mul, map_intCast]
      push_cast; ring
    rw [Complex.ofReal_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro m _
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro n _
    rw [Emn, Finset.mul_sum]
  rw [← key, Complex.ofReal_re]

lemma meanSquare_le (X : ℝ) (w : ℤ → ℝ) (V : ℕ) (c : ℕ → ℂ) :
    (∑ D ∈ auxRange X, w D * ‖∑ n ∈ Icc 1 V, c n * (kronecker D n : ℂ)‖ ^ 2) ≤
      ‖∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)),
          c m * (starRingEnd ℂ) (c n) * Emn X w m n‖ +
      ‖∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => ¬ IsSquare (m * n)),
          c m * (starRingEnd ℂ) (c n) * Emn X w m n‖ := by
  rw [meanSquare_expand]
  have hsplit : ∑ m ∈ Icc 1 V, ∑ n ∈ Icc 1 V, c m * (starRingEnd ℂ) (c n) * Emn X w m n =
      ∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)),
          c m * (starRingEnd ℂ) (c n) * Emn X w m n +
      ∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => ¬ IsSquare (m * n)),
          c m * (starRingEnd ℂ) (c n) * Emn X w m n := by
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl; intro m _
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  exact (Complex.re_le_norm _).trans (norm_add_le _ _)

lemma sq_part_le (X C₀ : ℝ) (w : ℤ → ℝ) (hw : IsAuxMeasure X C₀ w) (V : ℕ) (c : ℕ → ℂ) :
    ‖∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)),
          c m * (starRingEnd ℂ) (c n) * Emn X w m n‖ ≤
      ∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)), ‖c m‖ * ‖c n‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => (norm_sum_le _ _).trans
    (sum_le_sum fun n _ => ?_))
  rw [norm_mul, norm_mul, Complex.norm_conj]
  calc ‖c m‖ * ‖c n‖ * ‖Emn X w m n‖ ≤ ‖c m‖ * ‖c n‖ * 1 :=
        mul_le_mul_of_nonneg_left (Emn_norm_le_one X C₀ w hw m n) (by positivity)
    _ = _ := mul_one _

lemma nonsq_part_le (X C₀ : ℝ) (w : ℤ → ℝ) (hw : IsAuxMeasure X C₀ w) (hL : 0 ≤ Real.log X)
    (hX : 0 < X) (V : ℕ) (c : ℕ → ℂ) :
    ‖∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => ¬ IsSquare (m * n)),
          c m * (starRingEnd ℂ) (c n) * Emn X w m n‖ ≤
      max C₀ 0 * Real.log X * X ^ (-(9 / 10 : ℝ)) * (∑ n ∈ Icc 1 V, ‖c n‖ * n) ^ 2 := by
  have hK : 0 ≤ max C₀ 0 * Real.log X * X ^ (-(9 / 10 : ℝ)) := by
    have := le_max_right C₀ 0; positivity
  calc _ ≤ ∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => ¬ IsSquare (m * n)),
        ‖c m‖ * ‖c n‖ * (max C₀ 0 * ((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ))) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => (norm_sum_le _ _).trans
          (sum_le_sum fun n hn => ?_))
        rw [norm_mul, norm_mul, Complex.norm_conj]
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm hn
        exact mul_le_mul_of_nonneg_left (Emn_nonsq_le X C₀ w hw hL hX m n hm.1 hn.1.1 hn.2)
          (by positivity)
    _ ≤ ∑ m ∈ Icc 1 V, ∑ n ∈ Icc 1 V,
        ‖c m‖ * ‖c n‖ * (max C₀ 0 * ((m : ℝ) * n) * Real.log X * X ^ (-(9 / 10 : ℝ))) := by
        apply sum_le_sum; intro m _
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro n _ _
        have := le_max_right C₀ 0
        positivity
    _ = max C₀ 0 * Real.log X * X ^ (-(9 / 10 : ℝ)) * (∑ n ∈ Icc 1 V, ‖c n‖ * n) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        apply sum_congr rfl; intro m _
        rw [Finset.mul_sum]
        apply sum_congr rfl; intro n _
        ring

lemma sum_c_mul_le (A : ℝ) (hA : 0 ≤ A) (J V : ℕ) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ A * (divisorFn J n : ℝ) / Real.sqrt (n : ℝ)) :
    ∑ n ∈ Icc 1 V, ‖c n‖ * n ≤ A * ((V : ℝ) * Real.sqrt V) * (1 + Real.log V) ^ J := by
  calc ∑ n ∈ Icc 1 V, ‖c n‖ * n
      ≤ ∑ n ∈ Icc 1 V, A * ((V : ℝ) * Real.sqrt V) * ((divisorFn J n : ℝ) / n) := by
        apply sum_le_sum; intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnV : n ≤ V := (Finset.mem_Icc.mp hn).2
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
        have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
        have hnV' : (n : ℝ) ≤ V := by exact_mod_cast hnV
        have hkey : (n : ℝ) * Real.sqrt n ≤ V * Real.sqrt V :=
          mul_le_mul hnV' (Real.sqrt_le_sqrt hnV') hs0.le (Nat.cast_nonneg _)
        calc ‖c n‖ * n ≤ A * (divisorFn J n : ℝ) / Real.sqrt n * n :=
              mul_le_mul_of_nonneg_right (hc n) (Nat.cast_nonneg _)
          _ = A * (divisorFn J n : ℝ) * Real.sqrt n := by
              rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
          _ ≤ A * (divisorFn J n : ℝ) * ((V : ℝ) * Real.sqrt V / n) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [le_div_iff₀ hn0]; linarith
          _ = A * ((V : ℝ) * Real.sqrt V) * ((divisorFn J n : ℝ) / n) := by ring
    _ = A * ((V : ℝ) * Real.sqrt V) * ∑ n ∈ Icc 1 V, (divisorFn J n : ℝ) / n := by
        rw [Finset.mul_sum]
    _ ≤ A * ((V : ℝ) * Real.sqrt V) * (1 + Real.log V) ^ J :=
        mul_le_mul_of_nonneg_left (sum_divisorFn_div_le J V) (by positivity)

/-- The Euler product bound for the square sums of `F₀`. -/
lemma sum_F0_sq_le (J : ℕ) (L : ℝ) (hL : 1 ≤ L) (V : ℕ) (hV : (V : ℝ) ≤ Real.exp L) :
    ∑ k ∈ Icc 1 V, (F0 J * F0 J) (k * k) ≤
      Real.exp (60 * tailConst (2 * J + 1)) * L ^ (60 * tailConst (2 * J + 1)) := by
  set T := tailConst (2 * J + 1)
  have hT := tailConst_nonneg (2 * J + 1)
  have hloc : ∀ p : ℕ, p.Prime → ∀ R : ℕ, ∑ r ∈ range R, (F0 J * F0 J) (p ^ r * p ^ r) ≤
      1 + 2 * T / p := by
    intro p hp R
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp; positivity
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hR]
    have h0 : (F0 J * F0 J) (p ^ 0 * p ^ 0) = 1 := by
      simp [((F0_isMult J).mul (F0_isMult J)).map_one]
    rw [h0]
    have := tail_le (2 * J + 1) 1 hp.two_le R
    have hle : ∑ r ∈ Ico (0 + 1) R, (F0 J * F0 J) (p ^ r * p ^ r) ≤
        ∑ r ∈ Ico 1 R, ((2 * r + 1 : ℝ)) ^ (2 * J + 1) / (p : ℝ) ^ r := by
      apply sum_le_sum; intro r _
      rw [← pow_add, ← two_mul]; exact F0_conv_sq_le J hp r
    calc 1 + ∑ r ∈ Ico (0 + 1) R, (F0 J * F0 J) (p ^ r * p ^ r)
        ≤ 1 + (2 / p) ^ 1 * T := by linarith
      _ = 1 + 2 * T / p := by ring
  have h1 := euler_le (fun k => (F0 J * F0 J) (k * k)) (fun n => conv_nonneg _ (F0_nonneg J) _)
    (by simp [((F0_isMult J).mul (F0_isMult J)).map_one])
    (fun hmn => sqconv_mul _ (F0_isMult J) hmn) (fun p => 2 * T / p)
    (fun p hp R => by simpa [mul_pow] using hloc p hp R) V
  have h2 := prod_one_add_le_exp (Nat.primesLE V) (fun p => 2 * T / p) (fun p _ => by positivity)
  have h3 := sum_inv_prime_le L hL V hV
  have hsum : ∑ p ∈ Nat.primesLE V, 2 * T / (p : ℝ) = 2 * T * ∑ p ∈ Nat.primesLE V, (1 : ℝ) / p := by
    rw [Finset.mul_sum]; apply sum_congr rfl; intro p _; ring
  have hLpos : 0 < L := by linarith
  calc ∑ k ∈ Icc 1 V, (F0 J * F0 J) (k * k) ≤ ∏ p ∈ Nat.primesLE V, (1 + 2 * T / p) := h1
    _ ≤ Real.exp (∑ p ∈ Nat.primesLE V, 2 * T / (p : ℝ)) := h2
    _ ≤ Real.exp (60 * T * (1 + Real.log L)) := by
        rw [Real.exp_le_exp, hsum]
        nlinarith
    _ = Real.exp (60 * T) * L ^ (60 * T) := by
        rw [Real.rpow_def_of_pos hLpos, ← Real.exp_add]; ring_nf

theorem lemma_4_2 : Lemma_4_2 := by
  intro J _hJ C₀
  set T := tailConst (2 * J + 1)
  have hT := tailConst_nonneg (2 * J + 1)
  refine ⟨60 * T + (2 * J + 1 : ℕ), Real.exp (60 * T) + max C₀ 0, Real.exp 2, ?_⟩
  intro X hX w hw V hV A hA c hc
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 2) hX
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by norm_num)) hX
  have hL2 : 2 ≤ Real.log X := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hX
  set L := Real.log X with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hC : 0 ≤ max C₀ 0 := le_max_right _ _
  have hX20 : X ^ (1 / 20 : ℝ) ≤ X := by
    calc X ^ (1 / 20 : ℝ) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one X
  have hVe : (V : ℝ) ≤ Real.exp L := by rw [hLdef, Real.exp_log hX0]; linarith
  have hlogV : 1 + Real.log V ≤ L := by
    rcases Nat.eq_zero_or_pos V with h0 | h0
    · simp [h0]; linarith
    · have hV0 : (0 : ℝ) < V := by exact_mod_cast h0
      have : Real.log V ≤ L / 20 := by
        calc Real.log V ≤ Real.log (X ^ (1 / 20 : ℝ)) := Real.log_le_log hV0 hV
          _ = L / 20 := by rw [Real.log_rpow hX0]; ring
      linarith
  have hlogV0 : 0 ≤ 1 + Real.log V := by
    rcases Nat.eq_zero_or_pos V with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ V := by exact_mod_cast h0
      linarith [Real.log_nonneg this]
  have hV3 : (V : ℝ) ^ 3 * X ^ (-(9 / 10 : ℝ)) ≤ 1 := by
    have h1 : (V : ℝ) ^ 3 ≤ X ^ (3 / 20 : ℝ) := by
      calc (V : ℝ) ^ 3 ≤ (X ^ (1 / 20 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hV 3
        _ = X ^ (3 / 20 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    calc (V : ℝ) ^ 3 * X ^ (-(9 / 10 : ℝ)) ≤ X ^ (3 / 20 : ℝ) * X ^ (-(9 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = X ^ (3 / 20 + -(9 / 10) : ℝ) := by rw [Real.rpow_add hX0]
      _ ≤ X ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = 1 := Real.rpow_zero X
  -- the nonsquare part
  have hS := sum_c_mul_le A hA J V c hc
  have hS0 : 0 ≤ ∑ n ∈ Icc 1 V, ‖c n‖ * n := sum_nonneg fun n _ => by positivity
  have hnonsq := nonsq_part_le X C₀ w hw (by linarith) hX0 V c
  have hsqV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hb : ‖∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => ¬ IsSquare (m * n)),
          c m * (starRingEnd ℂ) (c n) * Emn X w m n‖ ≤
        max C₀ 0 * A ^ 2 * X ^ (-(9 / 10 : ℝ)) * (V : ℝ) ^ (3 : ℕ) * L ^ (2 * J + 1 : ℕ) := by
    calc _ ≤ max C₀ 0 * L * X ^ (-(9 / 10 : ℝ)) * (∑ n ∈ Icc 1 V, ‖c n‖ * n) ^ 2 := hnonsq
      _ ≤ max C₀ 0 * L * X ^ (-(9 / 10 : ℝ)) *
            (A * ((V : ℝ) * Real.sqrt V) * (1 + Real.log V) ^ J) ^ 2 := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS 2) (by positivity)
      _ = max C₀ 0 * L * X ^ (-(9 / 10 : ℝ)) * (A ^ 2 * (V : ℝ) ^ 3 * (1 + Real.log V) ^ (2 * J)) := by
          rw [mul_pow, mul_pow, mul_pow, sq (Real.sqrt _), hsqV, ← pow_mul]; ring
      _ ≤ max C₀ 0 * L * X ^ (-(9 / 10 : ℝ)) * (A ^ 2 * (V : ℝ) ^ 3 * L ^ (2 * J)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogV0 hlogV _) (by positivity)
      _ = max C₀ 0 * A ^ 2 * X ^ (-(9 / 10 : ℝ)) * (V : ℝ) ^ (3 : ℕ) * L ^ (2 * J + 1 : ℕ) := by
          ring
  -- the square part
  have hsq : ‖∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)),
          c m * (starRingEnd ℂ) (c n) * Emn X w m n‖ ≤
        A ^ 2 * (Real.exp (60 * T) * L ^ (60 * T)) := by
    have hcF : ∀ n : ℕ, ‖c n‖ ≤ A * F0 J n := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have := hc 0; simp at this; simp [this]
      · rw [F0_apply J hn.ne']; have := hc n; rwa [mul_div_assoc] at this
    calc _ ≤ ∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)),
          ‖c m‖ * ‖c n‖ := sq_part_le X C₀ w hw V c
      _ ≤ ∑ m ∈ Icc 1 V, ∑ n ∈ (Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)),
          A ^ 2 * (F0 J m * F0 J n) := by
          apply sum_le_sum; intro m _; apply sum_le_sum; intro n _
          calc ‖c m‖ * ‖c n‖ ≤ (A * F0 J m) * (A * F0 J n) :=
                mul_le_mul (hcF m) (hcF n) (norm_nonneg _) (by have := F0_nonneg J m; positivity)
            _ = _ := by ring
      _ ≤ ∑ k ∈ Icc 1 V, ∑ x ∈ (k * k).divisorsAntidiagonal, A ^ 2 * (F0 J x.1 * F0 J x.2) :=
          sum_sq_le V (fun x => A ^ 2 * (F0 J x.1 * F0 J x.2))
            (fun x => by have := F0_nonneg J x.1; have := F0_nonneg J x.2; positivity)
      _ = A ^ 2 * ∑ k ∈ Icc 1 V, (F0 J * F0 J) (k * k) := by
          rw [Finset.mul_sum]; apply sum_congr rfl; intro k _
          rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
      _ ≤ A ^ 2 * (Real.exp (60 * T) * L ^ (60 * T)) :=
          mul_le_mul_of_nonneg_left (sum_F0_sq_le J L hL1 V hVe) (by positivity)
  have hLpow1 : L ^ (60 * T) ≤ L ^ (60 * T + (2 * J + 1 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hLpow2 : L ^ (2 * J + 1 : ℕ) ≤ L ^ (60 * T + (2 * J + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  refine ⟨?_, ?_⟩
  · calc _ ≤ _ := meanSquare_le X w V c
      _ ≤ A ^ 2 * (Real.exp (60 * T) * L ^ (60 * T)) +
          max C₀ 0 * A ^ 2 * X ^ (-(9 / 10 : ℝ)) * (V : ℝ) ^ (3 : ℕ) * L ^ (2 * J + 1 : ℕ) :=
          add_le_add hsq hb
      _ ≤ A ^ 2 * (Real.exp (60 * T) * L ^ (60 * T + (2 * J + 1 : ℕ) : ℝ)) +
          max C₀ 0 * A ^ 2 * L ^ (60 * T + (2 * J + 1 : ℕ) : ℝ) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hLpow1 (Real.exp_pos _).le) (by positivity)
          · have : X ^ (-(9 / 10 : ℝ)) * (V : ℝ) ^ (3 : ℕ) ≤ 1 := by rw [mul_comm]; exact hV3
            calc max C₀ 0 * A ^ 2 * X ^ (-(9 / 10 : ℝ)) * (V : ℝ) ^ (3 : ℕ) * L ^ (2 * J + 1 : ℕ)
                = max C₀ 0 * A ^ 2 * (X ^ (-(9 / 10 : ℝ)) * (V : ℝ) ^ (3 : ℕ)) *
                    L ^ (2 * J + 1 : ℕ) := by ring
              _ ≤ max C₀ 0 * A ^ 2 * 1 * L ^ (60 * T + (2 * J + 1 : ℕ) : ℝ) := by
                  apply mul_le_mul (mul_le_mul_of_nonneg_left this (by positivity)) hLpow2
                    (by positivity) (by positivity)
              _ = _ := by ring
      _ = (Real.exp (60 * T) + max C₀ 0) * A ^ 2 * L ^ (60 * T + (2 * J + 1 : ℕ) : ℝ) := by ring
  · calc _ ≤ max C₀ 0 * A ^ 2 * X ^ (-(9 / 10 : ℝ)) * (V : ℝ) ^ (3 : ℕ) * L ^ (2 * J + 1 : ℕ) := hb
      _ ≤ (Real.exp (60 * T) + max C₀ 0) * A ^ 2 * X ^ (-(9 / 10 : ℝ)) * (V : ℝ) ^ (3 : ℕ) *
            L ^ (2 * J + 1 : ℕ) := by
          gcongr
          linarith [Real.exp_pos (60 * T)]
/-! ## Multiplicative functions from prime powers; the Dirichlet inverse -/

/-- A function on `ℕ` as an arithmetic function (forgetting the value at `0`). -/
def toAF (f : ℕ → ℂ) : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩

lemma toAF_apply (f : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) : toAF f n = f n := by simp [toAF, hn]

lemma toAF_isMult (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hmul : ∀ a n : ℕ, Nat.Coprime a n → f (a * n) = f a * f n) : (toAF f).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [toAF, h1], ?_⟩
  intro m n hm hn hmn
  rw [toAF_apply f (mul_ne_zero hm hn), toAF_apply f hm, toAF_apply f hn, hmul m n hmn]

/-- The multiplicative function with prescribed values at prime powers. -/
def multExt (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod fun p k => f (p ^ k), by simp⟩

lemma multExt_isMult (f : ℕ → ℂ) : (multExt f).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [multExt], ?_⟩
  intro m n hm hn hmn
  simp only [multExt, ArithmeticFunction.coe_mk, mul_ne_zero hm hn, hm, hn, ite_false]
  rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index_of_disjoint]
  rw [Nat.support_factorization, Nat.support_factorization]
  exact hmn.disjoint_primeFactors

lemma multExt_prime_pow (f : ℕ → ℂ) (h1 : f 1 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    multExt f (p ^ k) = f (p ^ k) := by
  simp only [multExt, ArithmeticFunction.coe_mk, pow_ne_zero k hp.ne_zero, ite_false]
  rw [hp.factorization_pow, Finsupp.prod_single_index (by simp [h1])]

lemma conv_prime_pow' {R : Type*} [CommSemiring R] (F G : ArithmeticFunction R) {p : ℕ}
    (hp : p.Prime) (m : ℕ) :
    (F * G) (p ^ m) = ∑ i ∈ range (m + 1), F (p ^ i) * G (p ^ (m - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b),
    Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl; intro i hi
  rw [Nat.pow_div (by simp at hi; omega) hp.pos]

lemma dirInv_prime_pow (lam ρ : ℕ → ℂ) (hρ : IsDirichletInverse lam ρ) {p : ℕ} (hp : p.Prime)
    (ℓ : ℕ) : ∑ i ∈ range (ℓ + 1), lam (p ^ i) * ρ (p ^ (ℓ - i)) = if ℓ = 0 then 1 else 0 := by
  have h := hρ (p ^ ℓ) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
  rw [Nat.sum_divisors_prime_pow hp] at h
  have hpow : p ^ ℓ = 1 ↔ ℓ = 0 := by
    rw [Nat.pow_eq_one]; exact ⟨fun h' => h'.resolve_left hp.one_lt.ne', Or.inr⟩
  simp only [hpow] at h
  rw [← h]
  apply sum_congr rfl; intro i hi
  rw [Nat.pow_div (by simp at hi; omega) hp.pos]

/-- The Dirichlet inverse of a multiplicative function is multiplicative. -/
lemma dirInv_isMult (lam ρ : ℕ → ℂ) (h1 : lam 1 = 1)
    (hmul : ∀ a n : ℕ, Nat.Coprime a n → lam (a * n) = lam a * lam n)
    (hρ : IsDirichletInverse lam ρ) : (toAF ρ).IsMultiplicative := by
  have hρ1 : ρ 1 = 1 := by
    have := hρ 1 le_rfl; simpa [h1] using this
  have hL := toAF_isMult lam h1 hmul
  have hinv : toAF lam * toAF ρ = 1 := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => toAF lam a * toAF ρ b),
      ArithmeticFunction.one_apply, ← hρ n hn]
    apply sum_congr rfl; intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hnd : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    rw [toAF_apply _ hd0, toAF_apply _ hnd]
  have hS := multExt_isMult ρ
  have hLS : toAF lam * multExt ρ = 1 := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hL.mul hS) _
      ArithmeticFunction.isMultiplicative_one]
    intro p k hp
    rw [conv_prime_pow' _ _ hp, ArithmeticFunction.one_apply]
    have hpk : p ^ k = 1 ↔ k = 0 := by
      rw [Nat.pow_eq_one]; exact ⟨fun h' => h'.resolve_left hp.one_lt.ne', Or.inr⟩
    simp only [hpk]
    rw [← dirInv_prime_pow lam ρ hρ hp k]
    apply sum_congr rfl; intro i _
    rw [toAF_apply _ (pow_ne_zero _ hp.ne_zero), multExt_prime_pow ρ hρ1 hp]
  have : multExt ρ = toAF ρ := by
    calc multExt ρ = (toAF ρ * toAF lam) * multExt ρ := by rw [mul_comm (toAF ρ), hinv, one_mul]
      _ = toAF ρ * (toAF lam * multExt ρ) := by rw [mul_assoc]
      _ = toAF ρ := by rw [hLS, mul_one]
  rw [← this]; exact hS

/-! ## Coefficient bounds from the recursion (2.1) -/

lemma sum_Icc_eq_sum_range (g : ℕ → ℂ) (ℓ : ℕ) :
    ∑ s ∈ Icc 1 ℓ, g s = ∑ i ∈ range ℓ, g (i + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma sum_Icc_eq_sum_range' (g : ℕ → ℝ) (ℓ : ℕ) :
    ∑ s ∈ Icc 1 ℓ, g s = ∑ i ∈ range ℓ, g (i + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The recursion `ℓ f_ℓ = ∑_{s=1}^ℓ β_s f_{ℓ-s}` with `|β_s| ≤ h + 1` gives
`|f_ℓ| ≤ binom(h+ℓ, h) = d_{h+1}(p^ℓ)`. -/
lemma rec_bound (f β : ℕ → ℂ) (h : ℕ) (hf0 : f 0 = 1)
    (hβ : ∀ s : ℕ, 1 ≤ s → ‖β s‖ ≤ (h : ℝ) + 1)
    (hrec : ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℂ) * f ℓ = ∑ s ∈ Icc 1 ℓ, β s * f (ℓ - s)) :
    ∀ ℓ : ℕ, ‖f ℓ‖ ≤ ((h + ℓ).choose h : ℝ) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp [hf0]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hmain : ((k + 1 : ℕ) : ℝ) * ‖f (k + 1)‖ ≤
        ((k + 1 : ℕ) : ℝ) * ((h + (k + 1)).choose h : ℝ) := by
      have e1 : ((k + 1 : ℕ) : ℝ) * ‖f (k + 1)‖ = ‖∑ s ∈ Icc 1 (k + 1), β s * f (k + 1 - s)‖ := by
        rw [← hrec (k + 1) (by omega), norm_mul, Complex.norm_natCast]
      rw [e1]
      calc ‖∑ s ∈ Icc 1 (k + 1), β s * f (k + 1 - s)‖
          ≤ ∑ s ∈ Icc 1 (k + 1), ((h : ℝ) + 1) * ((h + (k + 1 - s)).choose h : ℝ) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
            have hs' := Finset.mem_Icc.mp hs
            rw [norm_mul]
            exact mul_le_mul (hβ s hs'.1) (ih _ (by omega)) (norm_nonneg _) (by positivity)
        _ = ((h : ℝ) + 1) * ∑ i ∈ range (k + 1), ((i + h).choose h : ℝ) := by
            rw [← Finset.mul_sum, sum_Icc_eq_sum_range' (fun s => ((h + (k + 1 - s)).choose h : ℝ))]
            congr 1
            rw [← Finset.sum_range_reflect]
            apply sum_congr rfl; intro i hi
            simp at hi
            congr 2; omega
        _ = ((h : ℝ) + 1) * ((k + h + 1).choose (h + 1) : ℝ) := by
            rw [← Nat.cast_sum, Nat.sum_range_add_choose]
        _ = ((k + 1 : ℕ) : ℝ) * ((h + (k + 1)).choose h : ℝ) := by
            have := Nat.choose_succ_right_eq (h + (k + 1)) h
            rw [show h + (k + 1) - h = k + 1 by omega,
              show k + h + 1 = h + (k + 1) by omega] at *
            have h' : (((h + (k + 1)).choose (h + 1) * (h + 1) : ℕ) : ℝ) =
                (((h + (k + 1)).choose h * (k + 1) : ℕ) : ℝ) := by rw [this]
            push_cast at h' ⊢
            linarith
    exact le_of_mul_le_mul_left hmain hk

/-! ### The Dirichlet inverse satisfies the negated recursion -/

open PowerSeries in
/-- The Euler operator `u d/du` on formal power series. -/
def eulerOp (F : PowerSeries ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => (n : ℂ) * coeff n F

open PowerSeries in
lemma eulerOp_mul (F G : PowerSeries ℂ) : eulerOp (F * G) = eulerOp F * G + F * eulerOp G := by
  ext n
  simp only [eulerOp, coeff_mk, coeff_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]; push_cast; ring

open PowerSeries in
lemma eulerOp_one : eulerOp 1 = 0 := by
  ext n
  simp only [eulerOp, coeff_mk, coeff_one, map_zero]
  split_ifs with h <;> simp [h]

lemma sum_ite_zero_eq (β F : ℕ → ℂ) (ℓ : ℕ) :
    ∑ s ∈ range (ℓ + 1), (if s = 0 then 0 else β s) * F (ℓ - s) =
      ∑ s ∈ Icc 1 ℓ, β s * F (ℓ - s) := by
  rw [Finset.sum_range_succ', sum_Icc_eq_sum_range]
  simp

open PowerSeries in
lemma inv_rec (P Q β : ℕ → ℂ)
    (hinv : ∀ ℓ : ℕ, ∑ i ∈ range (ℓ + 1), P i * Q (ℓ - i) = if ℓ = 0 then 1 else 0)
    (hrec : ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℂ) * P ℓ = ∑ s ∈ Icc 1 ℓ, β s * P (ℓ - s)) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℂ) * Q ℓ = ∑ s ∈ Icc 1 ℓ, (-β s) * Q (ℓ - s) := by
  set PP := PowerSeries.mk P
  set QQ := PowerSeries.mk Q
  set BB := PowerSeries.mk fun s => if s = 0 then (0 : ℂ) else β s
  have hcoeff : ∀ (G : ℕ → ℂ) (ℓ : ℕ), coeff ℓ (BB * PowerSeries.mk G) =
      ∑ s ∈ Icc 1 ℓ, β s * G (ℓ - s) := by
    intro G ℓ
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i BB * coeff j (PowerSeries.mk G))]
    simp only [BB, coeff_mk]
    exact sum_ite_zero_eq β G ℓ
  have hPQ : PP * QQ = 1 := by
    ext ℓ
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i PP * coeff j QQ), coeff_one]
    simp only [PP, QQ, coeff_mk]
    exact hinv ℓ
  have hEP : eulerOp PP = BB * PP := by
    ext ℓ
    rw [hcoeff]
    simp only [eulerOp, coeff_mk, PP]
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · exact hrec ℓ hℓ
  have h1 : eulerOp PP * QQ + PP * eulerOp QQ = 0 := by
    rw [← eulerOp_mul, hPQ, eulerOp_one]
  have hEQ : eulerOp QQ = -(BB * QQ) := by
    calc eulerOp QQ = QQ * (PP * eulerOp QQ) := by
          rw [← mul_assoc, mul_comm QQ PP, hPQ, one_mul]
      _ = QQ * (-(BB * PP * QQ)) := by
          rw [hEP] at h1; rw [eq_neg_of_add_eq_zero_right h1]
      _ = -(BB * QQ) * (PP * QQ) := by ring
      _ = -(BB * QQ) := by rw [hPQ, mul_one]
  intro ℓ hℓ
  have := congrArg (coeff ℓ) hEQ
  simp only [eulerOp, coeff_mk, map_neg, QQ] at this
  rw [this, hcoeff, ← Finset.sum_neg_distrib]
  apply sum_congr rfl; intro s _; ring
/-! ## The coefficients of §4.3 -/

lemma norm_le_divisorFn (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (J : ℕ)
    (hpp : ∀ p k : ℕ, p.Prime → ‖f (p ^ k)‖ ≤ (divisorFn J (p ^ k) : ℝ)) (n : ℕ) :
    ‖f n‖ ≤ (divisorFn J n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [divisorFn]
  rw [hf.multiplicative_factorization f hn.ne', divisorFn,
    (divisorFn_isMult J).multiplicative_factorization _ hn.ne']
  simp only [Finsupp.prod, Nat.cast_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  exact hpp p _ (Nat.prime_of_mem_primeFactors (by simpa using hp))

lemma lam_prime_pow_le {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : ‖A.lam j (p ^ k)‖ ≤ (divisorFn (A.H + 1) (p ^ k) : ℝ) := by
  rw [divisorFn_prime_pow A.H hp]
  exact rec_bound (fun ℓ => A.lam j (p ^ ℓ)) (fun s => A.b j p s) A.H (by simp [hA.one j])
    (fun s hs => (hA.bound j p s hp hs).trans (by linarith))
    (fun ℓ hℓ => hA.log_factor j p ℓ hp hℓ) k

lemma rho_prime_pow_le {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖ρ (p ^ k)‖ ≤ (divisorFn (A.H + 1) (p ^ k) : ℝ) := by
  have hρ1 : ρ 1 = 1 := by have := hρ 1 le_rfl; simpa [hA.one j] using this
  have hrec := inv_rec (fun ℓ => A.lam j (p ^ ℓ)) (fun ℓ => ρ (p ^ ℓ)) (fun s => A.b j p s)
    (dirInv_prime_pow _ ρ hρ hp) (fun ℓ hℓ => hA.log_factor j p ℓ hp hℓ)
  rw [divisorFn_prime_pow A.H hp]
  exact rec_bound (fun ℓ => ρ (p ^ ℓ)) (fun s => -A.b j p s) A.H (by simp [hρ1])
    (fun s hs => by rw [norm_neg]; exact (hA.bound j p s hp hs).trans (by linarith)) hrec k

/-- `λ(n) n^{-iθ}` as an arithmetic function. -/
def lamT (lam : ℕ → ℂ) (θ : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else lam n / (n : ℂ) ^ ((θ : ℂ) * Complex.I), by simp⟩

lemma lamT_apply (lam : ℕ → ℂ) (θ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    lamT lam θ n = lam n / (n : ℂ) ^ ((θ : ℂ) * Complex.I) := by simp [lamT, hn]

lemma norm_cpow_I (θ : ℝ) {n : ℕ} (hn : n ≠ 0) : ‖(n : ℂ) ^ ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

lemma lamT_isMult (lam : ℕ → ℂ) (θ : ℝ) (h1 : lam 1 = 1)
    (hmul : ∀ a n : ℕ, Nat.Coprime a n → lam (a * n) = lam a * lam n) :
    (lamT lam θ).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [lamT, h1], ?_⟩
  intro a n ha hn han
  rw [lamT_apply _ _ (mul_ne_zero ha hn), lamT_apply _ _ ha, lamT_apply _ _ hn, hmul a n han,
    Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have h1 : (a : ℂ) ^ ((θ : ℂ) * Complex.I) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_cpow_I θ ha]; norm_num
  have h2 : (n : ℂ) ^ ((θ : ℂ) * Complex.I) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_cpow_I θ hn]; norm_num
  field_simp

lemma norm_lamT (lam : ℕ → ℂ) (θ : ℝ) (n : ℕ) : ‖lamT lam θ n‖ = ‖toAF lam n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [lamT_apply _ _ hn.ne', toAF_apply _ hn.ne', norm_div, norm_cpow_I θ hn.ne', div_one]

lemma norm_sum_conv_le (F G : ArithmeticFunction ℂ) (J K : ℕ)
    (hF : ∀ k : ℕ, ‖F k‖ ≤ (divisorFn J k : ℝ)) (hG : ∀ k : ℕ, ‖G k‖ ≤ (divisorFn K k : ℝ))
    (n : ℕ) (S : Finset (ℕ × ℕ)) (hS : S ⊆ n.divisorsAntidiagonal) :
    ‖∑ x ∈ S, F x.1 * G x.2‖ ≤ (divisorFn (J + K) n : ℝ) := by
  calc ‖∑ x ∈ S, F x.1 * G x.2‖ ≤ ∑ x ∈ S, (divisorFn J x.1 : ℝ) * divisorFn K x.2 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        rw [norm_mul]; exact mul_le_mul (hF _) (hG _) (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (divisorFn J x.1 : ℝ) * divisorFn K x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ = (divisorFn (J + K) n : ℝ) := by
        rw [divisorFn, pow_add, ArithmeticFunction.mul_apply]; push_cast; rfl

/-- The real function `‖f(n)‖`. -/
def normAF (f : ArithmeticFunction ℂ) : ArithmeticFunction ℝ := ⟨fun n => ‖f n‖, by simp⟩

lemma normAF_isMult (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) :
    (normAF f).IsMultiplicative :=
  ⟨by simp [normAF, hf.map_one], fun hmn => by simp [normAF, hf.map_mul_of_coprime hmn]⟩

/-- Facts on `ξ = p^{-iθ}`. -/
lemma xi_bounds (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I)‖ = 1 ∧
    ‖1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 * min 1 (|θ| * Real.log p) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hξ : 1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((-(θ * Real.log p) : ℝ) : ℂ)) := by
    rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log]
    congr 1; push_cast; ring
  have hn1 : ‖1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I)‖ = 1 := by
    rw [norm_div, norm_cpow_I θ hp.ne_zero]; simp
  refine ⟨hn1, ?_⟩
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have h1 : ‖1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| * Real.log p := by
    rw [hξ]
    calc _ ≤ ‖(-(θ * Real.log p) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |θ| * Real.log p := by rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hlp]
  have h2 : ‖1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
    calc _ ≤ ‖1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hn1]; norm_num
  rcases le_total 1 (|θ| * Real.log p) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; nlinarith [abs_nonneg θ]
/-! ### The convolution `c_t = λ_t * ρ` -/

/-- `c_t(n) = ∑_{uv = n} λ(u) u^{-iθ} ρ(v)` with `θ = at`. -/
def ct {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (θ : ℝ) : ArithmeticFunction ℂ :=
  lamT (A.lam j) θ * toAF ρ

lemma ct_isMult {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (θ : ℝ) : (ct A j ρ θ).IsMultiplicative :=
  (lamT_isMult _ θ (hA.one j) (hA.mult j)).mul (dirInv_isMult _ ρ (hA.one j) (hA.mult j) hρ)

lemma toAF_lam_le {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (k : ℕ) :
    ‖toAF (A.lam j) k‖ ≤ (divisorFn (A.H + 1) k : ℝ) :=
  norm_le_divisorFn _ (toAF_isMult _ (hA.one j) (hA.mult j)) _ (fun p k hp => by
    rw [toAF_apply _ (pow_ne_zero _ hp.ne_zero)]; exact lam_prime_pow_le A hA j hp k) k

lemma toAF_rho_le {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (k : ℕ) :
    ‖toAF ρ k‖ ≤ (divisorFn (A.H + 1) k : ℝ) :=
  norm_le_divisorFn _ (dirInv_isMult _ ρ (hA.one j) (hA.mult j) hρ) _ (fun p k hp => by
    rw [toAF_apply _ (pow_ne_zero _ hp.ne_zero)]; exact rho_prime_pow_le A hA j ρ hρ hp k) k

lemma sum_ct_le {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (θ : ℝ) (n : ℕ) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ n.divisorsAntidiagonal) :
    ‖∑ x ∈ S, lamT (A.lam j) θ x.1 * toAF ρ x.2‖ ≤ (divisorFn (2 * A.H + 2) n : ℝ) := by
  rw [show 2 * A.H + 2 = (A.H + 1) + (A.H + 1) by ring]
  exact norm_sum_conv_le _ _ _ _ (fun k => by rw [norm_lamT]; exact toAF_lam_le A hA j k)
    (toAF_rho_le A hA j ρ hρ) n S hS

lemma ct_le {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (θ : ℝ) (n : ℕ) :
    ‖ct A j ρ θ n‖ ≤ (divisorFn (2 * A.H + 2) n : ℝ) := by
  rw [ct, ArithmeticFunction.mul_apply]
  exact sum_ct_le A hA j ρ hρ θ n _ subset_rfl

lemma rho_one {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) : ρ 1 = 1 := by
  have := hρ 1 le_rfl; simpa [hA.one j] using this

lemma ct_prime {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    ct A j ρ θ p = A.lam j p * (1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I) - 1) := by
  have hinv := dirInv_prime_pow _ ρ hρ hp 1
  have h := conv_prime_pow' (lamT (A.lam j) θ) (toAF ρ) hp 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.sub_self, Nat.sub_zero, one_ne_zero, ite_false] at hinv h
  rw [ct, h, lamT_apply _ _ one_ne_zero, toAF_apply _ hp.ne_zero, lamT_apply _ _ hp.ne_zero,
    toAF_apply _ one_ne_zero]
  rw [hA.one j, rho_one A hA j ρ hρ] at hinv ⊢
  simp only [Nat.cast_one, Complex.one_cpow, div_one, one_mul, mul_one] at hinv ⊢
  have : ρ p = -A.lam j p := by linear_combination hinv
  rw [this]; ring

lemma ct_prime_sq {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    ct A j ρ θ (p ^ 2) = A.lam j p * ρ p * (1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I) - 1) +
      A.lam j (p ^ 2) * ((1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I)) ^ 2 - 1) := by
  have hinv := dirInv_prime_pow _ ρ hρ hp 2
  have h := conv_prime_pow' (lamT (A.lam j) θ) (toAF ρ) hp 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    show (2 : ℕ) - 0 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl, Nat.sub_self,
    two_ne_zero, ite_false] at hinv h
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [ct, h, lamT_apply _ _ one_ne_zero, toAF_apply _ hp2, lamT_apply _ _ hp.ne_zero,
    toAF_apply _ hp.ne_zero, lamT_apply _ _ hp2, toAF_apply _ one_ne_zero]
  rw [hA.one j, rho_one A hA j ρ hρ] at hinv ⊢
  have hcp : ((p ^ 2 : ℕ) : ℂ) ^ ((θ : ℂ) * Complex.I) =
      ((p : ℂ) ^ ((θ : ℂ) * Complex.I)) ^ 2 := by
    rw [Nat.cast_pow, sq, sq, Complex.natCast_mul_natCast_cpow]
  have hne : (p : ℂ) ^ ((θ : ℂ) * Complex.I) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_cpow_I θ hp.ne_zero]; norm_num
  rw [hcp]
  simp only [Nat.cast_one, Complex.one_cpow, div_one, one_mul, mul_one] at hinv ⊢
  have : ρ (p ^ 2) = -(A.lam j p * ρ p) - A.lam j (p ^ 2) := by linear_combination hinv
  rw [this]; field_simp; ring

/-- `‖c_t(p)‖ ≤ 2 M u_p`, `‖c_t(p²)‖ ≤ 6 M² u_p` with `M = 3^{H+1}`. -/
lemma ct_small {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖ct A j ρ θ p‖ ≤ 2 * (3 : ℝ) ^ (A.H + 1) * min 1 (|θ| * Real.log p) ∧
    ‖ct A j ρ θ (p ^ 2)‖ ≤ 6 * ((3 : ℝ) ^ (A.H + 1)) ^ 2 * min 1 (|θ| * Real.log p) := by
  set M := (3 : ℝ) ^ (A.H + 1)
  set u := min 1 (|θ| * Real.log p)
  set ξ := 1 / (p : ℂ) ^ ((θ : ℂ) * Complex.I)
  obtain ⟨hξ1, hξ⟩ := xi_bounds θ hp
  have hu0 : 0 ≤ u := le_min zero_le_one
    (mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hdp : (divisorFn (A.H + 1) p : ℝ) ≤ M := by
    have := divisorFn_prime_pow_le (A.H + 1) hp 1
    rw [pow_one] at this
    have h' : ((1 + 1) ^ (A.H + 1) : ℕ) ≤ 3 ^ (A.H + 1) := Nat.pow_le_pow_left (by norm_num) _
    simp only [M]; exact_mod_cast this.trans h'
  have hdp2 : (divisorFn (A.H + 1) (p ^ 2) : ℝ) ≤ M := by
    have := divisorFn_prime_pow_le (A.H + 1) hp 2
    simp only [M]; exact_mod_cast this
  have hlp : ‖A.lam j p‖ ≤ M := by
    have := lam_prime_pow_le A hA j hp 1; rw [pow_one] at this; linarith
  have hrp : ‖ρ p‖ ≤ M := by
    have := rho_prime_pow_le A hA j ρ hρ hp 1; rw [pow_one] at this; linarith
  have hlp2 : ‖A.lam j (p ^ 2)‖ ≤ M := (lam_prime_pow_le A hA j hp 2).trans hdp2
  have hξ2 : ‖ξ ^ 2 - 1‖ ≤ 4 * u := by
    have e : ξ ^ 2 - 1 = (ξ - 1) * (ξ + 1) := by ring
    have h2 : ‖ξ + 1‖ ≤ 2 := by
      calc ‖ξ + 1‖ ≤ ‖ξ‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [hξ1]; norm_num
    rw [e, norm_mul]
    calc ‖ξ - 1‖ * ‖ξ + 1‖ ≤ (2 * u) * 2 := mul_le_mul hξ h2 (norm_nonneg _) (by positivity)
      _ = 4 * u := by ring
  constructor
  · rw [ct_prime A hA j ρ hρ θ hp, norm_mul]
    calc ‖A.lam j p‖ * ‖ξ - 1‖ ≤ M * (2 * u) := mul_le_mul hlp hξ (norm_nonneg _) (by positivity)
      _ = 2 * M * u := by ring
  · rw [ct_prime_sq A hA j ρ hρ θ hp]
    calc ‖A.lam j p * ρ p * (ξ - 1) + A.lam j (p ^ 2) * (ξ ^ 2 - 1)‖
        ≤ ‖A.lam j p‖ * ‖ρ p‖ * ‖ξ - 1‖ + ‖A.lam j (p ^ 2)‖ * ‖ξ ^ 2 - 1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul]
      _ ≤ M * M * (2 * u) + M * (4 * u) := by
          apply add_le_add
          · exact mul_le_mul (mul_le_mul hlp hrp (norm_nonneg _) (by positivity)) hξ
              (norm_nonneg _) (by positivity)
          · exact mul_le_mul hlp2 hξ2 (norm_nonneg _) (by positivity)
      _ ≤ 6 * M ^ 2 * u := by
          have h := mul_le_mul_of_nonneg_right hM1 (show 0 ≤ M * (4 * u) by positivity)
          nlinarith [h]

/-! ### The majorizing Euler product for the square products -/

/-- `F(n) = ‖c_t(n)‖ n^{-1/2-a}`. -/
def Fa {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (θ a : ℝ) : ArithmeticFunction ℝ :=
  (normAF (ct A j ρ θ)).pmul (rpowAF (-(1 / 2 + a)))

lemma Fa_apply {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (θ a : ℝ) {n : ℕ}
    (hn : n ≠ 0) : Fa A j ρ θ a n = ‖ct A j ρ θ n‖ * (n : ℝ) ^ (-(1 / 2 + a)) := by
  rw [Fa, ArithmeticFunction.pmul_apply, rpowAF_apply _ hn]; rfl

lemma Fa_isMult {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (θ a : ℝ) : (Fa A j ρ θ a).IsMultiplicative :=
  (normAF_isMult _ (ct_isMult A hA j ρ hρ θ)).pmul (rpowAF_isMult _)

lemma Fa_nonneg {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (θ a : ℝ) (n : ℕ) :
    0 ≤ Fa A j ρ θ a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Fa_apply _ _ _ _ _ hn.ne']; positivity

lemma Fa_le_F0 {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (θ a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    Fa A j ρ θ a n ≤ F0 (2 * A.H + 2) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Fa_apply _ _ _ _ _ hn.ne']
  simp only [F0, ArithmeticFunction.pmul_apply, ArithmeticFunction.natCoe_apply,
    rpowAF_apply _ hn.ne']
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply mul_le_mul (ct_le A hA j ρ hρ θ n) _ (by positivity) (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

lemma rpow_neg_one_add (a : ℝ) {p : ℕ} (hp : 0 < p) :
    (p : ℝ) ^ (-(1 + 2 * a)) = Real.exp (-(2 * a * Real.log p)) / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_def_of_pos hp', show Real.log p * -(1 + 2 * a) = -Real.log p + -(2 * a * Real.log p)
    by ring, Real.exp_add, Real.exp_neg, Real.exp_log hp']
  field_simp

/-- The local factor at `p` of the square products. -/
lemma Fa_local {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (a t : ℝ) (ha : 0 < a) {p : ℕ} (hp : p.Prime)
    (R : ℕ) :
    ∑ r ∈ range R, (Fa A j ρ (a * t) a * Fa A j ρ (a * t) a) (p ^ r * p ^ r) ≤
      1 + (16 * ((3 : ℝ) ^ (A.H + 1)) ^ 2 * min 1 (a * |t| * Real.log p) *
        (Real.exp (-(2 * a * Real.log p)) / p) +
        (2 / p) ^ 2 * tailConst (2 * (2 * A.H + 2) + 1)) := by
  set F := Fa A j ρ (a * t) a
  set M := (3 : ℝ) ^ (A.H + 1)
  set u := min 1 (a * |t| * Real.log p)
  set g : ℕ → ℝ := fun r => (F * F) (p ^ r * p ^ r)
  have hF0 : ∀ n : ℕ, 0 ≤ F n := Fa_nonneg A j ρ (a * t) a
  have hg0 : ∀ r : ℕ, 0 ≤ g r := fun r => conv_nonneg F hF0 _
  have hFm := Fa_isMult A hA j ρ hρ (a * t) a
  have hsplit : ∑ r ∈ range R, g r ≤ ∑ r ∈ range 2, g r + ∑ r ∈ Ico 2 R, g r := by
    rcases le_or_gt 2 R with h | h
    · rw [Finset.sum_range_add_sum_Ico _ h]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h.le)
        (fun r _ _ => hg0 r)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hF1 : F 1 = 1 := hFm.map_one
  have hg0' : g 0 = 1 := by simp [g, hF1]
  have hg1 : g 1 ≤ 16 * M ^ 2 * u * (Real.exp (-(2 * a * Real.log p)) / p) := by
    simp only [g, pow_one]
    rw [show p * p = p ^ 2 by ring, conv_prime_pow F hp 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      show (2 : ℕ) - 0 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl, Nat.sub_self, hF1]
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [Fa_apply _ _ _ _ _ hp2, Fa_apply _ _ _ _ _ hp.ne_zero]
    have hw : ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 + a)) = Real.exp (-(2 * a * Real.log p)) / p := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul hp0.le, ← rpow_neg_one_add a hp.pos]
      congr 1; push_cast; ring
    have hw' : ((p : ℝ) ^ (-(1 / 2 + a))) * ((p : ℝ) ^ (-(1 / 2 + a))) =
        Real.exp (-(2 * a * Real.log p)) / p := by
      rw [← Real.rpow_add hp0, ← rpow_neg_one_add a hp.pos]; congr 1; ring
    obtain ⟨h1, h2⟩ := ct_small A hA j ρ hρ (a * t) hp
    rw [abs_mul, abs_of_pos ha] at h1 h2
    have hu0 : 0 ≤ u := le_min zero_le_one
      (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
    have hu1 : u ≤ 1 := min_le_left _ _
    have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
    have hW : 0 ≤ Real.exp (-(2 * a * Real.log p)) / p := by positivity
    set c1 := ‖ct A j ρ (a * t) p‖
    set c2 := ‖ct A j ρ (a * t) (p ^ 2)‖
    have hc1 : 0 ≤ c1 := norm_nonneg _
    have hc1sq : c1 * c1 ≤ 4 * M ^ 2 * u := by
      have h3 : c1 * c1 ≤ (2 * M * u) * (2 * M * u) := mul_le_mul h1 h1 hc1 (by positivity)
      have hu2 : u * u ≤ u := by nlinarith
      have h4 : (2 * M * u) * (2 * M * u) = 4 * M ^ 2 * (u * u) := by ring
      have h5 : 4 * M ^ 2 * (u * u) ≤ 4 * M ^ 2 * u := mul_le_mul_of_nonneg_left hu2 (by positivity)
      linarith
    calc 1 * (c2 * ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 + a))) +
          c1 * (p : ℝ) ^ (-(1 / 2 + a)) * (c1 * (p : ℝ) ^ (-(1 / 2 + a))) +
          c2 * ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 + a)) * 1
        = (2 * c2 + c1 * c1) * (Real.exp (-(2 * a * Real.log p)) / p) := by
          rw [hw, ← hw']; ring
      _ ≤ (2 * (6 * M ^ 2 * u) + 4 * M ^ 2 * u) * (Real.exp (-(2 * a * Real.log p)) / p) := by
          apply mul_le_mul_of_nonneg_right _ hW; linarith
      _ = 16 * M ^ 2 * u * (Real.exp (-(2 * a * Real.log p)) / p) := by ring
  have hgt : ∑ r ∈ Ico 2 R, g r ≤ (2 / p) ^ 2 * tailConst (2 * (2 * A.H + 2) + 1) := by
    calc ∑ r ∈ Ico 2 R, g r ≤ ∑ r ∈ Ico 2 R,
          ((2 * r + 1 : ℝ)) ^ (2 * (2 * A.H + 2) + 1) / (p : ℝ) ^ r := by
          apply sum_le_sum; intro r _
          simp only [g]
          rw [← pow_add, ← two_mul]
          exact (conv_mono F (F0 (2 * A.H + 2)) hF0
            (Fa_le_F0 A hA j ρ hρ (a * t) a ha.le) _).trans (F0_conv_sq_le _ hp r)
      _ ≤ _ := tail_le _ 2 hp.two_le R
  calc ∑ r ∈ range R, g r ≤ ∑ r ∈ range 2, g r + ∑ r ∈ Ico 2 R, g r := hsplit
    _ = 1 + g 1 + ∑ r ∈ Ico 2 R, g r := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hg0']
    _ ≤ _ := by linarith

lemma sum_inv_sq_primes_le (Y : ℕ) : ∑ p ∈ Nat.primesLE Y, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  calc ∑ p ∈ Nat.primesLE Y, (1 : ℝ) / (p : ℝ) ^ 2 = ∑ p ∈ Nat.primesLE Y, ((p : ℝ) ^ 2)⁻¹ := by
        simp only [one_div]
    _ ≤ ∑ i ∈ Ioo 1 (Y + 1), ((i : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have := Nat.mem_primesLE.mp hp
          simp only [Finset.mem_Ioo]; exact ⟨this.2.one_lt, by omega⟩
        · intro _ _ _; positivity
    _ ≤ 2 / ((1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 1 (Y + 1)
    _ = 1 := by norm_num

/-- The square products in `E|R_λ|²` for `n ≤ Y`. -/
lemma sum_Fa_sq_le {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (a t : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (Y : ℕ) :
    ∑ k ∈ Icc 1 Y, (Fa A j ρ (a * t) a * Fa A j ρ (a * t) a) (k * k) ≤
      Real.exp (224 * ((3 : ℝ) ^ (A.H + 1)) ^ 2 + 4 * tailConst (2 * (2 * A.H + 2) + 1)) *
        (2 + |t|) ^ (48 * ((3 : ℝ) ^ (A.H + 1)) ^ 2) := by
  set F := Fa A j ρ (a * t) a
  set M := (3 : ℝ) ^ (A.H + 1)
  set T := tailConst (2 * (2 * A.H + 2) + 1)
  have hT := tailConst_nonneg (2 * (2 * A.H + 2) + 1)
  have hFm := Fa_isMult A hA j ρ hρ (a * t) a
  have hF0 : ∀ n : ℕ, 0 ≤ F n := Fa_nonneg A j ρ (a * t) a
  have hF1 : F 1 = 1 := hFm.map_one
  set α : ℕ → ℝ := fun p => 16 * M ^ 2 * min 1 (a * |t| * Real.log p) *
    (Real.exp (-(2 * a * Real.log p)) / p) + (2 / p) ^ 2 * T
  have hα : ∀ p ∈ Nat.primesLE Y, 0 ≤ α p := by
    intro p hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    have : 0 ≤ min 1 (a * |t| * Real.log p) := le_min zero_le_one
      (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)))
    positivity
  have h1 := euler_le (fun k => (F * F) (k * k)) (fun n => conv_nonneg _ hF0 _)
    (by simp [hF1]) (fun hmn => sqconv_mul _ hFm hmn) α
    (fun p hp R => by simpa [mul_pow] using Fa_local A hA j ρ hρ a t ha hp R) Y
  have h2 := prod_one_add_le_exp (Nat.primesLE Y) α hα
  have h3 := sum_min_le a t ha ha1 Y
  have h4 := sum_inv_sq_primes_le Y
  have hsum : ∑ p ∈ Nat.primesLE Y, α p = 16 * M ^ 2 * ∑ p ∈ Nat.primesLE Y,
      min 1 (a * |t| * Real.log p) * (Real.exp (-(2 * a * Real.log p)) / p) +
      4 * T * ∑ p ∈ Nat.primesLE Y, (1 : ℝ) / (p : ℝ) ^ 2 := by
    simp only [α, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro p _ <;> ring
  have hM : 0 ≤ 16 * M ^ 2 := by positivity
  have ht : 0 < 2 + |t| := by positivity
  calc ∑ k ∈ Icc 1 Y, (F * F) (k * k) ≤ ∏ p ∈ Nat.primesLE Y, (1 + α p) := h1
    _ ≤ Real.exp (∑ p ∈ Nat.primesLE Y, α p) := h2
    _ ≤ Real.exp (16 * M ^ 2 * (14 + 3 * Real.log (2 + |t|)) + 4 * T * 1) := by
        rw [Real.exp_le_exp, hsum]
        apply add_le_add (mul_le_mul_of_nonneg_left h3 hM)
          (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = Real.exp (224 * M ^ 2 + 4 * T) * (2 + |t|) ^ (48 * M ^ 2) := by
        rw [Real.rpow_def_of_pos ht, ← Real.exp_add]; ring_nf
/-! ### The product `D_λ(a(1+it)) B_λ(a)` -/

lemma natCast_cpow_ne_zero {n : ℕ} (hn : n ≠ 0) (s : ℂ) : (n : ℂ) ^ s ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; simp [hn]

lemma regroup (Y : ℕ) (f : ℕ × ℕ → ℂ) :
    ∑ x ∈ Icc 1 Y ×ˢ Icc 1 Y, f x =
      ∑ n ∈ Icc 1 (Y * Y), ∑ x ∈ n.divisorsAntidiagonal.filter
        (fun x : ℕ × ℕ => x.1 ≤ Y ∧ x.2 ≤ Y), f x := by
  rw [← Finset.sum_biUnion]
  · congr 1; ext x
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_filter,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨h1, h1Y⟩, ⟨h2, h2Y⟩⟩
      exact ⟨x.1 * x.2, ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos h1 h2).ne',
        Nat.mul_le_mul h1Y h2Y⟩, ⟨rfl, (Nat.mul_pos h1 h2).ne'⟩, h1Y, h2Y⟩
    · rintro ⟨n, ⟨-, -⟩, ⟨hxn, hn0⟩, h1Y, h2Y⟩
      have h1 : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hxn; exact hn0 hxn.symm
      have h2 : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hxn; exact hn0 hxn.symm
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr h1, h1Y⟩, ⟨Nat.one_le_iff_ne_zero.mpr h2, h2Y⟩⟩
  · intro n _ m _ hnm
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx hx'
    exact hnm (hx.1.1.symm.trans hx'.1.1)

/-- The coefficient of `χ_D(n) n^{-1/2-a}` in `D_λ(a(1+it)) B_λ(a)`. -/
def eCoef (lam ρ : ℕ → ℂ) (θ : ℝ) (Y n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal.filter (fun x : ℕ × ℕ => x.1 ≤ Y ∧ x.2 ≤ Y),
    lamT lam θ x.1 * toAF ρ x.2

lemma dirPoly_mul (lam ρ : ℕ → ℂ) (a t : ℝ) (Y : ℕ) (D : ℤ) :
    dirPoly Y lam D ((a : ℂ) * (1 + (t : ℂ) * Complex.I)) * dirPoly Y ρ D (a : ℂ) =
      ∑ n ∈ Icc 1 (Y * Y), eCoef lam ρ (a * t) Y n * (kronecker D n : ℂ) /
        (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ)) := by
  rw [dirPoly, dirPoly, Finset.sum_mul_sum, ← Finset.sum_product', regroup]
  apply sum_congr rfl; intro n _
  rw [eCoef, Finset.sum_mul, Finset.sum_div]
  apply sum_congr rfl; intro x hx
  simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
  obtain ⟨⟨hxn, hn0⟩, -, -⟩ := hx
  have h1 : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hxn; exact hn0 hxn.symm
  have h2 : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hxn; exact hn0 hxn.symm
  have h1' : (x.1 : ℂ) ≠ 0 := by exact_mod_cast h1
  rw [lamT_apply _ _ h1, toAF_apply _ h2, ← hxn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    kronecker_mul, Int.cast_mul]
  have he : (1 / 2 : ℂ) + (a : ℂ) * (1 + (t : ℂ) * Complex.I) =
      ((1 / 2 : ℂ) + (a : ℂ)) + ((a * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.cpow_add _ _ h1']
  have n1 := natCast_cpow_ne_zero h1 ((1 / 2 : ℂ) + (a : ℂ))
  have n2 := natCast_cpow_ne_zero h2 ((1 / 2 : ℂ) + (a : ℂ))
  have n3 := natCast_cpow_ne_zero h1 (((a * t : ℝ) : ℂ) * Complex.I)
  field_simp

lemma eCoef_eq_ct {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (θ : ℝ) (Y n : ℕ)
    (hn : n ≤ Y) : eCoef (A.lam j) ρ θ Y n = ct A j ρ θ n := by
  rw [eCoef, ct, ArithmeticFunction.mul_apply, Finset.filter_true_of_mem]
  intro x hx
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ∣ n := ⟨x.2, hx'.1.symm⟩
  have h2 : x.2 ∣ n := ⟨x.1, by rw [mul_comm]; exact hx'.1.symm⟩
  exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hx'.2) h1).trans hn,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hx'.2) h2).trans hn⟩

/-- The coefficients of `R₁` (`n ≤ Y`). -/
def c1 {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (a t : ℝ) (n : ℕ) : ℂ :=
  ct A j ρ (a * t) n / (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ))

/-- The coefficients of `R₂` (`Y < n ≤ Y²`). -/
def c2 {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (a t : ℝ) (Y n : ℕ) : ℂ :=
  if Y < n then eCoef (A.lam j) ρ (a * t) Y n / (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ)) else 0

lemma dirPoly_mul_split {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (a t : ℝ) (Y : ℕ)
    (D : ℤ) :
    dirPoly Y (A.lam j) D ((a : ℂ) * (1 + (t : ℂ) * Complex.I)) * dirPoly Y ρ D (a : ℂ) =
      ∑ n ∈ Icc 1 Y, c1 A j ρ a t n * (kronecker D n : ℂ) +
      ∑ n ∈ Icc 1 (Y * Y), c2 A j ρ a t Y n * (kronecker D n : ℂ) := by
  rw [dirPoly_mul]
  set g : ℕ → ℂ := fun n => eCoef (A.lam j) ρ (a * t) Y n * (kronecker D n : ℂ) /
    (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ))
  have hsplit : ∀ n : ℕ, g n = (if n ≤ Y then g n else 0) + c2 A j ρ a t Y n * (kronecker D n : ℂ) := by
    intro n
    simp only [c2]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · simp only [g]; ring
    · omega
  rw [Finset.sum_congr rfl (fun n _ => hsplit n), Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  have hfil : (Icc 1 (Y * Y)).filter (fun n : ℕ => n ≤ Y) = Icc 1 Y := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans (Nat.le_mul_self Y)⟩, h2⟩
  rw [hfil]
  apply sum_congr rfl; intro n hn
  simp only [g, c1]
  rw [eCoef_eq_ct A j ρ (a * t) Y n (Finset.mem_Icc.mp hn).2]
  ring

lemma norm_cpow_half (a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ))‖ = Real.sqrt n * (n : ℝ) ^ a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  have : ((1 / 2 : ℂ) + (a : ℂ)).re = 1 / 2 + a := by simp
  rw [this, Real.rpow_add hn', Real.sqrt_eq_rpow]

lemma c1_le {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (a t : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    ‖c1 A j ρ a t n‖ ≤ 1 * (divisorFn (2 * A.H + 2) n : ℝ) / Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [c1]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [c1, norm_div, norm_cpow_half a hn.ne', one_mul]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have ha1 : 1 ≤ (n : ℝ) ^ a := Real.one_le_rpow hn' ha
  calc ‖ct A j ρ (a * t) n‖ / (Real.sqrt n * (n : ℝ) ^ a)
      ≤ (divisorFn (2 * A.H + 2) n : ℝ) / (Real.sqrt n * 1) := by
        apply div_le_div₀ (Nat.cast_nonneg _) (ct_le A hA j ρ hρ _ n) (by positivity)
        exact mul_le_mul_of_nonneg_left ha1 hs.le
    _ = _ := by rw [mul_one]

lemma c1_eq_Fa {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (a t : ℝ) (n : ℕ) :
    ‖c1 A j ρ a t n‖ = Fa A j ρ (a * t) a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [c1]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [c1, norm_div, norm_cpow_half a hn.ne', Fa_apply _ _ _ _ _ hn.ne', Real.rpow_neg hn'.le,
    Real.rpow_add hn', Real.sqrt_eq_rpow, div_eq_mul_inv]

lemma c2_le {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (a t : ℝ) (ha : 0 ≤ a) (Y : ℕ) (hY : 1 ≤ Y) (n : ℕ) :
    ‖c2 A j ρ a t Y n‖ ≤ (Y : ℝ) ^ (-a) * (divisorFn (2 * A.H + 2) n : ℝ) / Real.sqrt n := by
  simp only [c2]
  split_ifs with h
  · have hn : n ≠ 0 := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
    rw [norm_div, norm_cpow_half a hn]
    have he : ‖eCoef (A.lam j) ρ (a * t) Y n‖ ≤ (divisorFn (2 * A.H + 2) n : ℝ) :=
      sum_ct_le A hA j ρ hρ (a * t) n _
        (Finset.filter_subset (fun x : ℕ × ℕ => x.1 ≤ Y ∧ x.2 ≤ Y) _)
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
    have hYn : (Y : ℝ) ^ a ≤ (n : ℝ) ^ a :=
      Real.rpow_le_rpow hY'.le (by exact_mod_cast h.le) ha
    have hYa : 0 < (Y : ℝ) ^ a := Real.rpow_pos_of_pos hY' a
    rw [Real.rpow_neg hY'.le]
    calc ‖eCoef (A.lam j) ρ (a * t) Y n‖ / (Real.sqrt n * (n : ℝ) ^ a)
        ≤ (divisorFn (2 * A.H + 2) n : ℝ) / (Real.sqrt n * (Y : ℝ) ^ a) := by
          apply div_le_div₀ (Nat.cast_nonneg _) he (by positivity)
          exact mul_le_mul_of_nonneg_left hYn hs.le
      _ = ((Y : ℝ) ^ a)⁻¹ * (divisorFn (2 * A.H + 2) n : ℝ) / Real.sqrt n := by
          field_simp
  · simp only [norm_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
/-! ### The parameters (4.4)–(4.5) for large `X` -/

lemma cutoff_asymp (KJ CJ X₀ : ℝ) (k : ℕ) : ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
    X₀ ≤ X ∧ 1 ≤ cutoffY X ∧ ((cutoffY X * cutoffY X : ℕ) : ℝ) ≤ X ^ (1 / 20 : ℝ) ∧
    KJ * X ^ (-(9 / 10 : ℝ)) * (cutoffY X : ℝ) ^ (3 : ℕ) * Real.log X ^ k ≤ 1 ∧
    ∀ T : ℝ, 1 ≤ T → T ≤ Real.log X / Real.log (Real.log X) ^ (2 : ℕ) →
      KJ * ((cutoffY X : ℝ) ^ (-(1 / T))) ^ 2 * Real.log X ^ CJ ≤ 1 := by
  set K' := max KJ 0 + 1 with hK'
  have hK'pos : 0 < K' := by have := le_max_right KJ 0; linarith
  have hKJ : KJ ≤ K' := by have := le_max_left KJ 0; linarith
  set B := |CJ| + |Real.log (4 * K')| + 1 with hB
  have hB1 : 1 ≤ B := by have := abs_nonneg CJ; have := abs_nonneg (Real.log (4 * K')); linarith
  set ℓ₀ := max 1600 (B ^ 2)
  have hlo := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 33 / 40)).bound
    (show (0 : ℝ) < 1 / K' by positivity)
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max (max X₀ X₂) (Real.exp (Real.exp ℓ₀)), ?_⟩
  intro X hX
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX2 : X₂ ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hXe : Real.exp (Real.exp ℓ₀) ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXe
  set L := Real.log X with hL
  have hLe : Real.exp ℓ₀ ≤ L := by
    rw [hL, ← Real.log_exp (Real.exp ℓ₀)]; exact Real.log_le_log (Real.exp_pos _) hXe
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hLe
  set ℓ := Real.log L with hℓ
  have hℓ0 : ℓ₀ ≤ ℓ := by
    rw [hℓ, ← Real.log_exp ℓ₀]; exact Real.log_le_log (Real.exp_pos _) hLe
  have hℓ1600 : 1600 ≤ ℓ := le_trans (le_max_left _ _) hℓ0
  have hℓB : B ^ 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ0
  have hsq : 40 ≤ Real.sqrt ℓ := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hsqB : B ≤ Real.sqrt ℓ := (Real.le_sqrt (by linarith) (by linarith)).mpr hℓB
  have hsqpos : 0 < Real.sqrt ℓ := by linarith
  have hsqsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith)
  have hℓL : ℓ < L := by have := Real.log_le_sub_one_of_pos hLpos; linarith
  have hsqℓ : Real.sqrt ℓ ≤ ℓ := by nlinarith
  set E := Real.exp (L / Real.sqrt ℓ) with hEdef
  have hE1 : 1 ≤ L / Real.sqrt ℓ := by rw [le_div_iff₀ hsqpos]; linarith
  have hE40 : L / Real.sqrt ℓ ≤ L / 40 := div_le_div_of_nonneg_left hLpos.le (by norm_num) hsq
  have hYdef : cutoffY X = ⌊E⌋₊ := rfl
  have hEge : 2 ≤ E := by have := Real.add_one_le_exp (L / Real.sqrt ℓ); linarith
  have hY1 : 1 ≤ cutoffY X := by rw [hYdef]; exact (Nat.one_le_floor_iff E).mpr (by linarith)
  have hYle : (cutoffY X : ℝ) ≤ E := by rw [hYdef]; exact Nat.floor_le (by positivity)
  have hYge : E / 2 ≤ (cutoffY X : ℝ) := by
    have := Nat.lt_floor_add_one E; rw [← hYdef] at this; linarith
  have hY0 : (0 : ℝ) < cutoffY X := by linarith
  have hEX : E ≤ X ^ (1 / 40 : ℝ) := by
    rw [Real.rpow_def_of_pos hXpos]; exact Real.exp_le_exp.mpr (by rw [← hL]; linarith)
  have hX40 : 0 < X ^ (1 / 40 : ℝ) := by positivity
  refine ⟨hX0, hY1, ?_, ?_, ?_⟩
  · -- `Y² ≤ X^{1/20}`
    push_cast
    calc (cutoffY X : ℝ) * cutoffY X ≤ X ^ (1 / 40 : ℝ) * X ^ (1 / 40 : ℝ) :=
          mul_le_mul (hYle.trans hEX) (hYle.trans hEX) hY0.le hX40.le
      _ = X ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  · -- the nonsquare products
    have hY3 : (cutoffY X : ℝ) ^ (3 : ℕ) ≤ X ^ (3 / 40 : ℝ) := by
      calc (cutoffY X : ℝ) ^ (3 : ℕ) ≤ (X ^ (1 / 40 : ℝ)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ hY0.le (hYle.trans hEX) 3
        _ = X ^ (3 / 40 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    have hLk : L ^ k ≤ 1 / K' * X ^ (33 / 40 : ℝ) := by
      have := hX₂ X hX2
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Real.rpow_natCast] at this
      exact this
    have hP : 0 ≤ X ^ (-(9 / 10 : ℝ)) * (cutoffY X : ℝ) ^ (3 : ℕ) * L ^ k := by positivity
    calc KJ * X ^ (-(9 / 10 : ℝ)) * (cutoffY X : ℝ) ^ (3 : ℕ) * L ^ k
        = KJ * (X ^ (-(9 / 10 : ℝ)) * (cutoffY X : ℝ) ^ (3 : ℕ) * L ^ k) := by ring
      _ ≤ K' * (X ^ (-(9 / 10 : ℝ)) * X ^ (3 / 40 : ℝ) * (1 / K' * X ^ (33 / 40 : ℝ))) := by
          apply mul_le_mul hKJ _ hP hK'pos.le
          apply mul_le_mul (mul_le_mul_of_nonneg_left hY3 (by positivity)) hLk (by positivity)
            (by positivity)
      _ = X ^ (-(9 / 10 : ℝ)) * X ^ (3 / 40 : ℝ) * X ^ (33 / 40 : ℝ) := by
          field_simp
      _ = 1 := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
  · -- the tail `Y < n ≤ Y²`
    intro T hT1 hT2
    set a := 1 / T with ha
    have hTpos : 0 < T := by linarith
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := by rw [ha, div_le_one hTpos]; exact hT1
    have hℓpos : 0 < ℓ := by linarith
    have haℓ : ℓ ^ 2 / L ≤ a := by
      have h := one_div_le_one_div_of_le hTpos hT2
      rwa [one_div_div] at h
    have hlogY : L / Real.sqrt ℓ - Real.log 2 ≤ Real.log (cutoffY X) := by
      have : Real.log (E / 2) ≤ Real.log (cutoffY X) := Real.log_le_log (by positivity) hYge
      rwa [Real.log_div (by positivity) (by norm_num), hEdef, Real.log_exp] at this
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hkey : ℓ * Real.sqrt ℓ - Real.log 2 ≤ a * Real.log (cutoffY X) := by
      have h1 : a * (L / Real.sqrt ℓ - Real.log 2) ≤ a * Real.log (cutoffY X) :=
        mul_le_mul_of_nonneg_left hlogY ha0.le
      have h2 : ℓ ^ 2 / L * (L / Real.sqrt ℓ) ≤ a * (L / Real.sqrt ℓ) :=
        mul_le_mul_of_nonneg_right haℓ (by positivity)
      have h3 : ℓ ^ 2 / L * (L / Real.sqrt ℓ) = ℓ * Real.sqrt ℓ := by
        rw [div_mul_div_comm, eq_comm, eq_div_iff (by positivity)]
        calc ℓ * Real.sqrt ℓ * (L * Real.sqrt ℓ) = ℓ * (Real.sqrt ℓ * Real.sqrt ℓ) * L := by ring
          _ = ℓ ^ 2 * L := by rw [hsqsq]; ring
      have h4 : a * Real.log 2 ≤ Real.log 2 := by
        calc a * Real.log 2 ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right ha1 hl2'.le
          _ = Real.log 2 := one_mul _
      rw [h3] at h2
      have e : a * (L / Real.sqrt ℓ - Real.log 2) = a * (L / Real.sqrt ℓ) - a * Real.log 2 := by
        ring
      linarith
    have hYa : ((cutoffY X : ℝ) ^ (-a)) ^ 2 ≤ Real.exp (-(2 * (ℓ * Real.sqrt ℓ)) + 2 * Real.log 2) := by
      rw [Real.rpow_def_of_pos hY0, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast; linarith [hkey]
    have hLC : L ^ CJ ≤ Real.exp (ℓ * |CJ|) := by
      calc L ^ CJ ≤ L ^ |CJ| := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self CJ)
        _ = Real.exp (ℓ * |CJ|) := by rw [Real.rpow_def_of_pos hLpos]
    have hexp : Real.exp (-(2 * (ℓ * Real.sqrt ℓ)) + 2 * Real.log 2) * Real.exp (ℓ * |CJ|) ≤
        1 / K' := by
      rw [← Real.exp_add]
      have h4K : Real.log (4 * K') ≤ |Real.log (4 * K')| := le_abs_self _
      have hB' : ℓ * B ≤ ℓ * Real.sqrt ℓ := mul_le_mul_of_nonneg_left hsqB hℓpos.le
      have hℓ1 : 1 ≤ ℓ := by linarith
      have : -(2 * (ℓ * Real.sqrt ℓ)) + 2 * Real.log 2 + ℓ * |CJ| ≤ -Real.log K' := by
        have hl4 : Real.log (4 * K') = 2 * Real.log 2 + Real.log K' := by
          rw [Real.log_mul (by norm_num) hK'pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.log_pow]; norm_num
        have hsl : 0 ≤ ℓ * Real.sqrt ℓ := by positivity
        have hab : |Real.log (4 * K')| ≤ ℓ * |Real.log (4 * K')| :=
          le_mul_of_one_le_left (abs_nonneg _) hℓ1
        simp only [hB] at hB'
        have e : ℓ * (|CJ| + |Real.log (4 * K')| + 1) =
            ℓ * |CJ| + ℓ * |Real.log (4 * K')| + ℓ := by ring
        rw [e] at hB'
        linarith
      calc Real.exp (-(2 * (ℓ * Real.sqrt ℓ)) + 2 * Real.log 2 + ℓ * |CJ|)
          ≤ Real.exp (-Real.log K') := Real.exp_le_exp.mpr this
        _ = 1 / K' := by rw [Real.exp_neg, Real.exp_log hK'pos, one_div]
    have hP : 0 ≤ ((cutoffY X : ℝ) ^ (-a)) ^ 2 * L ^ CJ := by positivity
    calc KJ * ((cutoffY X : ℝ) ^ (-a)) ^ 2 * L ^ CJ
        = KJ * (((cutoffY X : ℝ) ^ (-a)) ^ 2 * L ^ CJ) := by ring
      _ ≤ K' * (Real.exp (-(2 * (ℓ * Real.sqrt ℓ)) + 2 * Real.log 2) * Real.exp (ℓ * |CJ|)) := by
          apply mul_le_mul hKJ (mul_le_mul hYa hLC (by positivity) (by positivity)) hP
            hK'pos.le
      _ ≤ K' * (1 / K') := mul_le_mul_of_nonneg_left hexp hK'pos.le
      _ = 1 := by field_simp

/-! ### Proposition 4.3 -/

lemma norm_add_sq_le (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_add_le u v
  have h0 : 0 ≤ ‖u + v‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]

theorem proposition_4_3 : Proposition_4_3 := by
  intro m A hA j ρ hρ C₀
  obtain ⟨CJ, KJ, X₀, h42⟩ := lemma_4_2 (2 * A.H + 2) (by omega) C₀
  obtain ⟨X₁, hX₁⟩ := cutoff_asymp KJ CJ X₀ (2 * (2 * A.H + 2) + 1)
  set M := (3 : ℝ) ^ (A.H + 1)
  set K₁ := Real.exp (224 * M ^ 2 + 4 * tailConst (2 * (2 * A.H + 2) + 1))
  refine ⟨48 * M ^ 2, 2 * K₁ + 4, X₁, ?_⟩
  intro X hX T hT1 hT2 w hw t
  obtain ⟨hX0, hY1, hYY, hc3, hc4⟩ := hX₁ X hX
  have hc4' := hc4 T hT1 hT2
  set Y := cutoffY X
  set a := 1 / T with ha
  have hTpos : 0 < T := by linarith
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hTpos]; exact hT1
  have hw0 : ∀ D : ℤ, 0 ≤ w D := hw.1
  have hYle : (Y : ℝ) ≤ X ^ (1 / 20 : ℝ) := by
    have : (Y : ℝ) ≤ ((Y * Y : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_self Y
    linarith
  -- the two pieces
  set R1 : ℤ → ℂ := fun D => ∑ n ∈ Icc 1 Y, c1 A j ρ a t n * (kronecker D n : ℂ)
  set R2 : ℤ → ℂ := fun D => ∑ n ∈ Icc 1 (Y * Y), c2 A j ρ a t Y n * (kronecker D n : ℂ)
  have hsplit : ∀ D : ℤ, dirPoly Y (A.lam j) D (((1 / T : ℝ) : ℂ) * (1 + (t : ℂ) * Complex.I)) *
      dirPoly Y ρ D ((1 / T : ℝ) : ℂ) = R1 D + R2 D := fun D =>
    dirPoly_mul_split A j ρ a t Y D
  -- `E|R₂|²` by Lemma 4.2 (a)
  have hR2 : ∑ D ∈ auxRange X, w D * ‖R2 D‖ ^ 2 ≤ 1 := by
    have := (h42 X hX0 w hw (Y * Y) hYY ((Y : ℝ) ^ (-a)) (by positivity) (c2 A j ρ a t Y)
      (c2_le A hA j ρ hρ a t ha0.le Y hY1)).1
    exact this.trans hc4'
  -- `E|R₁|²`: the square products by the Euler product, the others by Lemma 4.2 (b)
  have hR1 : ∑ D ∈ auxRange X, w D * ‖R1 D‖ ^ 2 ≤ K₁ * (2 + |t|) ^ (48 * M ^ 2) + 1 := by
    have hb := (h42 X hX0 w hw Y hYle 1 zero_le_one (c1 A j ρ a t)
      (c1_le A hA j ρ hρ a t ha0.le)).2
    have hb' : ‖∑ m ∈ Icc 1 Y, ∑ n ∈ (Icc 1 Y).filter (fun n : ℕ => ¬ IsSquare (m * n)),
        c1 A j ρ a t m * (starRingEnd ℂ) (c1 A j ρ a t n) * Emn X w m n‖ ≤ 1 := by
      refine hb.trans ?_
      calc KJ * 1 ^ 2 * X ^ (-(9 / 10 : ℝ)) * (Y : ℝ) ^ (3 : ℕ) *
            Real.log X ^ (2 * (2 * A.H + 2) + 1 : ℕ)
          = KJ * X ^ (-(9 / 10 : ℝ)) * (Y : ℝ) ^ (3 : ℕ) *
            Real.log X ^ (2 * (2 * A.H + 2) + 1 : ℕ) := by ring
        _ ≤ 1 := hc3
    have hsq : ‖∑ m ∈ Icc 1 Y, ∑ n ∈ (Icc 1 Y).filter (fun n : ℕ => IsSquare (m * n)),
        c1 A j ρ a t m * (starRingEnd ℂ) (c1 A j ρ a t n) * Emn X w m n‖ ≤
        K₁ * (2 + |t|) ^ (48 * M ^ 2) := by
      set F := Fa A j ρ (a * t) a
      have hF0 : ∀ n : ℕ, 0 ≤ F n := Fa_nonneg A j ρ (a * t) a
      calc _ ≤ ∑ m ∈ Icc 1 Y, ∑ n ∈ (Icc 1 Y).filter (fun n : ℕ => IsSquare (m * n)),
            ‖c1 A j ρ a t m‖ * ‖c1 A j ρ a t n‖ := sq_part_le X C₀ w hw Y _
        _ = ∑ m ∈ Icc 1 Y, ∑ n ∈ (Icc 1 Y).filter (fun n : ℕ => IsSquare (m * n)),
            F m * F n := by simp only [c1_eq_Fa, F]
        _ ≤ ∑ k ∈ Icc 1 Y, ∑ x ∈ (k * k).divisorsAntidiagonal, F x.1 * F x.2 :=
            sum_sq_le Y (fun x => F x.1 * F x.2) (fun x => mul_nonneg (hF0 _) (hF0 _))
        _ = ∑ k ∈ Icc 1 Y, (F * F) (k * k) := by
            apply sum_congr rfl; intro k _; rw [ArithmeticFunction.mul_apply]
        _ ≤ K₁ * (2 + |t|) ^ (48 * M ^ 2) := sum_Fa_sq_le A hA j ρ hρ a t ha0 ha1 Y
    calc _ ≤ _ := meanSquare_le X w Y (c1 A j ρ a t)
      _ ≤ K₁ * (2 + |t|) ^ (48 * M ^ 2) + 1 := add_le_add hsq hb'
  have hpow : 1 ≤ (2 + |t|) ^ (48 * M ^ 2) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  calc ∑ D ∈ auxRange X, w D * ‖dirPoly Y (A.lam j) D (((1 / T : ℝ) : ℂ) *
          (1 + (t : ℂ) * Complex.I)) * dirPoly Y ρ D ((1 / T : ℝ) : ℂ)‖ ^ 2
      = ∑ D ∈ auxRange X, w D * ‖R1 D + R2 D‖ ^ 2 := by
        apply sum_congr rfl; intro D _; rw [hsplit D]
    _ ≤ ∑ D ∈ auxRange X, w D * (2 * ‖R1 D‖ ^ 2 + 2 * ‖R2 D‖ ^ 2) := by
        apply sum_le_sum; intro D _
        exact mul_le_mul_of_nonneg_left (norm_add_sq_le _ _) (hw0 D)
    _ = 2 * ∑ D ∈ auxRange X, w D * ‖R1 D‖ ^ 2 + 2 * ∑ D ∈ auxRange X, w D * ‖R2 D‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply sum_congr rfl; intro D _; ring
    _ ≤ 2 * (K₁ * (2 + |t|) ^ (48 * M ^ 2) + 1) + 2 * 1 := by linarith
    _ ≤ (2 * K₁ + 4) * (2 + |t|) ^ (48 * M ^ 2) := by nlinarith [Real.exp_pos (224 * M ^ 2 + 4 * tailConst (2 * (2 * A.H + 2) + 1))]

end

end LocalSigns
