import LocalSigns.Stage5

set_option autoImplicit false

/-!
# Theorem 1.1 and Corollary 1.3 (i), under `NewformInputsAll` (round 5b, block M4)

Both are deduced from `Theorem_2_1`, taken as a hypothesis, and from the explicit hypothesis
`NewformInputsAll` of `Interfaces5b.lean` (Lemma 3.1 and the Atkin–Lehner–Li decomposition,
which mathlib lacks). So these are conditional results, not unconditional formalizations.

Route: for a real cusp form `f` with coefficients
`c` from `NewformInputs`, put `u_{jl} = χ_P(h_{jl}) h_{jl}^{-m₀} c_{jl}`, `m₀ = k/2`. Then
`x^{m₀} g_{f,P}(x) = u · U(x)` for `x > 0` (`twist_eq_dirComb`; summability from `lamPolyBound`,
reindexing `n + 1 = h (m + 1)`). For a prime `P > max h`, `f ≠ 0` gives `u ≠ 0` (through the
`q`-expansion, `eq_zero_of_re`), so the infimum over forms dominates the infimum over directions
(`iInf_le_iInf`), and (2.7), resp. (2.8) with `T₋ = 2L^α`, `T₊ = L^β/2`, applies to the data
`A`, `newformKernels k r h` (whose hypotheses are `newformKernelsHyp`).
-/

namespace LocalSigns

open Real Set Filter Topology UpperHalfPlane
open scoped ENNReal MatrixGroups

noncomputable section

namespace Theorem11

/-! ### The substitution term by term -/

/-- The term `n = h (m + 1)` of `x^{m₀} g_{f,P}(x)` coming from `(j, l)` is the `m`-th term of
`Re(u U_{j,K_h,χ}(x))`, with `u = χ(h) h^{-m₀} c`. (Probe `TermIdentity.lean`.) -/
theorem term_identity (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (hh : ℕ) (hpos : 0 < hh) (m : ℕ)
    (x : ℝ) (hx : 0 < x) (c lam : ℂ) (χh χm : ℤ) :
    x ^ (k / 2).toNat * ((c * lam).re * (((m + 1 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)) *
        ((χh * χm : ℤ) : ℝ) * Real.exp (-(((hh * (m + 1) : ℕ) : ℝ) * x))) =
      ((((χh : ℝ) * (hh : ℝ) ^ (-(((k / 2).toNat : ℕ) : ℝ)) : ℝ) : ℂ) * c *
        (lam * (χm : ℂ) / (Real.sqrt ((m : ℝ) + 1) : ℂ) *
          ((((hh : ℝ) * (((m : ℝ) + 1) * x)) ^ (k / 2).toNat *
            Real.exp (-((hh : ℝ) * (((m : ℝ) + 1) * x))) : ℝ) : ℂ))).re := by
  obtain ⟨(t : ℤ), rfl⟩ := hk
  set m₀ : ℕ := ((t + t) / 2).toNat with hm₀
  have hkm : ((t + t : ℤ) : ℝ) = 2 * (m₀ : ℝ) := by
    have : ((t + t) / 2).toNat = t.toNat := by omega
    rw [hm₀, this]
    have h2 : ((t.toNat : ℤ)) = t := Int.toNat_of_nonneg (by omega)
    have h3 : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast h2
    rw [h3]; push_cast; ring
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hhR : (0 : ℝ) < (hh : ℝ) := by exact_mod_cast hpos
  have hpow : (((m + 1 : ℕ) : ℝ) ^ ((((t + t : ℤ) : ℝ) - 1) / 2)) =
      ((m : ℝ) + 1) ^ m₀ / Real.sqrt ((m : ℝ) + 1) := by
    rw [hkm]
    push_cast
    rw [show (2 * (m₀ : ℝ) - 1) / 2 = (m₀ : ℝ) - 1 / 2 by ring,
      Real.rpow_sub hm1, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsq : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hm1).ne'
  rw [hpow]
  have e1 : (((hh : ℝ) * (((m : ℝ) + 1) * x)) ^ m₀ *
      Real.exp (-((hh : ℝ) * (((m : ℝ) + 1) * x))) : ℝ) =
      (hh : ℝ) ^ m₀ * ((m : ℝ) + 1) ^ m₀ * x ^ m₀ *
        Real.exp (-(((hh * (m + 1) : ℕ) : ℝ) * x)) := by
    push_cast; rw [mul_pow, mul_pow]; ring_nf
  rw [e1]
  have e2 : (lam * (χm : ℂ) / (Real.sqrt ((m : ℝ) + 1) : ℂ) *
      (((hh : ℝ) ^ m₀ * ((m : ℝ) + 1) ^ m₀ * x ^ m₀ *
        Real.exp (-(((hh * (m + 1) : ℕ) : ℝ) * x)) : ℝ) : ℂ)) =
      lam * (((χm : ℝ) / Real.sqrt ((m : ℝ) + 1) * ((hh : ℝ) ^ m₀ * ((m : ℝ) + 1) ^ m₀ *
        x ^ m₀ * Real.exp (-(((hh * (m + 1) : ℕ) : ℝ) * x))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e2]
  have e3 : ∀ (r s : ℝ) (c lam : ℂ), (((r : ℂ) * c) * (lam * (s : ℂ))).re =
      r * s * (c * lam).re := by
    intro (r : ℝ) (s : ℝ) (c : ℂ) (lam : ℂ)
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [e3]
  push_cast
  field_simp
  have : (hh : ℝ) ^ (-(m₀ : ℝ)) = ((hh : ℝ) ^ m₀)⁻¹ := by
    rw [Real.rpow_neg hhR.le, Real.rpow_natCast]
  rw [this]
  field_simp

/-! ### `f ≠ 0 ⇒ c ≠ 0` -/

lemma one_mem_strictPeriods_Gamma1 (N : ℕ) :
    (1 : ℝ) ∈ (((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine Subgroup.mem_map.2 ⟨ModularGroup.T, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem]
    simp [ModularGroup.T]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, Matrix.GeneralLinearGroup.upperRightHom]

theorem eq_zero_of_coeff (N : ℕ) (k : ℤ)
    (f : CuspForm ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)) k)
    (hc : ∀ n : ℕ, 1 ≤ n → LocalSigns.fourierCoeff f n = 0) : f = 0 := by
  have hΓ := one_mem_strictPeriods_Gamma1 N
  have : Fact (IsCusp OnePoint.infty ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ))) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hq : qExpansion 1 f = 0 := by
    ext (n : ℕ)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using CuspFormClass.qExpansion_coeff_zero f one_pos hΓ
    · simpa [LocalSigns.fourierCoeff] using hc n hn
  have hz : (⇑f : ℍ → ℂ) = 0 :=
    (qExpansion_eq_zero_iff one_pos (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)).1 hq
  ext (z : ℍ)
  simp [hz]

/-- A real cusp form with `Re a_f(n) = 0` for `n ≥ 1` is zero. -/
theorem eq_zero_of_re (N : ℕ) (k : ℤ)
    (f : CuspForm ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)) k) (hf : f ∈ realCuspForms N k)
    (hc : ∀ n : ℕ, 1 ≤ n → (LocalSigns.fourierCoeff f n).re = 0) : f = 0 :=
  eq_zero_of_coeff N k f fun (n : ℕ) (hn : 1 ≤ n) => Complex.ext (hc n hn) (hf n)

/-! ### The prime-sample character -/

lemma jacobi_abs_le_one (P : ℕ) (n : ℕ) : |((jacobiSym (n : ℤ) P : ℤ) : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy (n : ℤ) P with h | h | h <;> rw [h] <;> norm_num

lemma jacobi_mul (P : ℕ) (a b : ℕ) :
    jacobiSym ((a * b : ℕ) : ℤ) P = jacobiSym (a : ℤ) P * jacobiSym (b : ℤ) P := by
  push_cast
  exact jacobiSym.mul_left _ _ _

lemma jacobi_ne_zero (P h : ℕ) (hP : P.Prime) (h0 : 0 < h) (hlt : h < P) :
    jacobiSym (h : ℤ) P ≠ 0 := by
  have : Fact P.Prime := ⟨hP⟩
  rw [jacobiSym.legendreSym.to_jacobiSym P h |>.symm]
  intro H
  rw [legendreSym.eq_zero_iff] at H
  have : (P : ℤ) ∣ (h : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 H
  have : P ∣ h := by exact_mod_cast this
  exact absurd (Nat.le_of_dvd h0 this) (not_le.2 hlt)

/-! ### Summability -/

/-- The `n`-th term of `U_{j,K_h,χ}(x)` for `K_h(y) = (hy)^{m₀} e^{-hy}`. -/
def ksTerm (k : ℤ) (hh : ℕ) (lam : ℕ → ℂ) (χ : ℕ → ℤ) (x : ℝ) (n : ℕ) : ℂ :=
  lam (n + 1) * (χ (n + 1) : ℂ) / Real.sqrt (n + 1 : ℝ) *
    ((((hh : ℝ) * ((n + 1 : ℝ) * x)) ^ (k / 2).toNat *
      Real.exp (-((hh : ℝ) * ((n + 1 : ℝ) * x))) : ℝ) : ℂ)

lemma summable_shift_pow_exp (q : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable fun (n : ℕ) => ((n : ℝ) + 1) ^ q * Real.exp (-(s * ((n : ℝ) + 1))) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul q hs)
  refine h.congr fun (n : ℕ) => ?_
  push_cast
  ring_nf

lemma summable_ksTerm (k : ℤ) (hh : ℕ) (hpos : 0 < hh) (lam : ℕ → ℂ) (C K : ℝ)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam n‖ ≤ C * (n : ℝ) ^ K) (χ : ℕ → ℤ)
    (hχ : ∀ n : ℕ, |((χ n : ℤ) : ℝ)| ≤ 1) (x : ℝ) (hx : 0 < x) :
    Summable (ksTerm k hh lam χ x) := by
  set m₀ : ℕ := (k / 2).toNat
  set p : ℕ := ⌈K⌉₊
  have hhR : (0 : ℝ) < (hh : ℝ) := by exact_mod_cast hpos
  have hs : 0 < (hh : ℝ) * x := mul_pos hhR hx
  refine Summable.of_norm_bounded
    (((summable_shift_pow_exp (p + m₀) hs).mul_left (|C| * ((hh : ℝ) * x) ^ m₀))) ?_
  intro (n : ℕ)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hl : ‖lam (n + 1)‖ ≤ |C| * ((n : ℝ) + 1) ^ p := by
    have h1 := hlam (n + 1) (by omega)
    push_cast at h1
    have h2 : ((n : ℝ) + 1) ^ K ≤ ((n : ℝ) + 1) ^ (p : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil K)
    rw [Real.rpow_natCast] at h2
    have h3 : 0 ≤ ((n : ℝ) + 1) ^ K := Real.rpow_nonneg hn0.le K
    calc ‖lam (n + 1)‖ ≤ C * ((n : ℝ) + 1) ^ K := h1
      _ ≤ |C| * ((n : ℝ) + 1) ^ K := mul_le_mul_of_nonneg_right (le_abs_self C) h3
      _ ≤ |C| * ((n : ℝ) + 1) ^ p := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
  have hsq : 1 ≤ Real.sqrt ((n : ℝ) + 1) := Real.one_le_sqrt.2 hn1
  have hK0 : 0 ≤ ((hh : ℝ) * (((n : ℝ) + 1) * x)) ^ m₀ *
      Real.exp (-((hh : ℝ) * (((n : ℝ) + 1) * x))) := by positivity
  unfold ksTerm
  rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg hK0, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hχn := hχ (n + 1)
  have hA : ‖lam (n + 1)‖ * |((χ (n + 1) : ℤ) : ℝ)| / Real.sqrt ((n : ℝ) + 1) ≤
      |C| * ((n : ℝ) + 1) ^ p := by
    rw [div_le_iff₀ (by linarith)]
    calc ‖lam (n + 1)‖ * |((χ (n + 1) : ℤ) : ℝ)| ≤ ‖lam (n + 1)‖ * 1 :=
          mul_le_mul_of_nonneg_left hχn (norm_nonneg _)
      _ ≤ |C| * ((n : ℝ) + 1) ^ p * 1 := by linarith
      _ ≤ |C| * ((n : ℝ) + 1) ^ p * Real.sqrt ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have e0 : ((hh : ℝ) * (((n : ℝ) + 1) * x)) ^ m₀ *
      Real.exp (-((hh : ℝ) * (((n : ℝ) + 1) * x))) =
      ((hh : ℝ) * x) ^ m₀ * ((n : ℝ) + 1) ^ m₀ *
        Real.exp (-((hh : ℝ) * x * ((n : ℝ) + 1))) := by
    rw [show (hh : ℝ) * (((n : ℝ) + 1) * x) = (hh : ℝ) * x * ((n : ℝ) + 1) by ring, mul_pow]
  rw [e0]
  calc ‖lam (n + 1)‖ * |((χ (n + 1) : ℤ) : ℝ)| / Real.sqrt ((n : ℝ) + 1) *
        (((hh : ℝ) * x) ^ m₀ * ((n : ℝ) + 1) ^ m₀ *
          Real.exp (-((hh : ℝ) * x * ((n : ℝ) + 1))))
      ≤ |C| * ((n : ℝ) + 1) ^ p * (((hh : ℝ) * x) ^ m₀ * ((n : ℝ) + 1) ^ m₀ *
          Real.exp (-((hh : ℝ) * x * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _ = |C| * ((hh : ℝ) * x) ^ m₀ * (((n : ℝ) + 1) ^ (p + m₀) *
          Real.exp (-((hh : ℝ) * x * ((n : ℝ) + 1)))) := by ring

/-! ### One pair `(j, l)`: reindexing `n + 1 = h (m + 1)` -/

/-- The `(j, l)` part of the `n`-th term of `g_{f,P}(x)`. -/
def twTerm (k : ℤ) (hh : ℕ) (c : ℂ) (lam : ℕ → ℂ) (χ : ℕ → ℤ) (x : ℝ) (n : ℕ) : ℝ :=
  (if hh ∣ n + 1 then
      (c * lam ((n + 1) / hh)).re * (((n + 1) / hh : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)
    else 0) * (χ (n + 1) : ℝ) * Real.exp (-((n + 1 : ℝ) * x))

/-- The direction `u = χ(h) h^{-m₀} c`. -/
def uCoef (k : ℤ) (hh : ℕ) (χ : ℕ → ℤ) (c : ℂ) : ℂ :=
  ((((χ hh : ℤ) : ℝ) * (hh : ℝ) ^ (-(((k / 2).toNat : ℕ) : ℝ)) : ℝ) : ℂ) * c

lemma twTerm_reindex (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (hh : ℕ) (hpos : 0 < hh) (c : ℂ)
    (lam : ℕ → ℂ) (χ : ℕ → ℤ) (hχm : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (x : ℝ) (hx : 0 < x)
    (m : ℕ) :
    x ^ (k / 2).toNat * twTerm k hh c lam χ x (hh * (m + 1) - 1) =
      (uCoef k hh χ c * ksTerm k hh lam χ x m).re := by
  have h1 : 1 ≤ hh * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : hh * (m + 1) - 1 + 1 = hh * (m + 1) := Nat.sub_add_cancel h1
  have eR : (((hh * (m + 1) - 1 : ℕ) : ℝ) + 1) = ((hh * (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast e
  have hdvd : hh ∣ hh * (m + 1) - 1 + 1 := by rw [e]; exact dvd_mul_right hh (m + 1)
  have hdiv : (hh * (m + 1) - 1 + 1) / hh = m + 1 := by
    rw [e]; exact Nat.mul_div_cancel_left (m + 1) hpos
  unfold twTerm
  rw [ite_eq_left hdvd, hdiv, eR, e, hχm hh (m + 1)]
  unfold uCoef ksTerm
  rw [term_identity k hk hk2 hh hpos m x hx c (lam (m + 1)) (χ hh) (χ (m + 1))]

lemma twTerm_support (k : ℤ) (hh : ℕ) (c : ℂ) (lam : ℕ → ℂ) (χ : ℕ → ℤ)
    (x : ℝ) (n : ℕ) (hn : twTerm k hh c lam χ x n ≠ 0) :
    n ∈ Set.range fun (m : ℕ) => hh * (m + 1) - 1 := by
  have hd : hh ∣ n + 1 := by
    by_contra H
    apply hn
    unfold twTerm
    rw [ite_eq_right H]
    ring
  obtain ⟨(q : ℕ), (hq : n + 1 = hh * q)⟩ := hd
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, mul_zero] at hq; omega
    · exact h0
  refine ⟨q - 1, ?_⟩
  simp only
  rw [Nat.sub_add_cancel hq1, ← hq]
  omega

lemma reindex_injective (hh : ℕ) (hpos : 0 < hh) :
    Function.Injective fun (m : ℕ) => hh * (m + 1) - 1 := by
  intro (a : ℕ) (b : ℕ) (hab : hh * (a + 1) - 1 = hh * (b + 1) - 1)
  have ha : 1 ≤ hh * (a + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hb : 1 ≤ hh * (b + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have : hh * (a + 1) = hh * (b + 1) := by omega
  have := Nat.eq_of_mul_eq_mul_left hpos this
  omega

/-- The `(j, l)` part: summable, and `x^{m₀} ∑ₙ (j,l)-terms = Re(u U_{j,K_h,χ}(x))`. -/
lemma tsum_twTerm (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (hh : ℕ) (hpos : 0 < hh) (c : ℂ)
    (lam : ℕ → ℂ) (χ : ℕ → ℤ) (hχm : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (x : ℝ) (hx : 0 < x)
    (hG : Summable (ksTerm k hh lam χ x)) :
    Summable (twTerm k hh c lam χ x) ∧
      x ^ (k / 2).toNat * ∑' (n : ℕ), twTerm k hh c lam χ x n =
        (uCoef k hh χ c * ∑' (n : ℕ), ksTerm k hh lam χ x n).re := by
  set g : ℕ → ℕ := fun (m : ℕ) => hh * (m + 1) - 1 with hg
  have hginj : Function.Injective g := reindex_injective hh hpos
  have hxm : 0 < x ^ (k / 2).toNat := pow_pos hx _
  have hre : Summable fun (m : ℕ) => (uCoef k hh χ c * ksTerm k hh lam χ x m).re :=
    Complex.reCLM.summable (hG.mul_left (uCoef k hh χ c))
  have hcomp : ∀ m : ℕ, twTerm k hh c lam χ x (g m) =
      (uCoef k hh χ c * ksTerm k hh lam χ x m).re / x ^ (k / 2).toNat := by
    intro (m : ℕ)
    rw [eq_div_iff hxm.ne', mul_comm]
    exact twTerm_reindex k hk hk2 hh hpos c lam χ hχm x hx m
  have hzero : ∀ n ∉ Set.range g, twTerm k hh c lam χ x n = 0 := by
    intro (n : ℕ) (hn : n ∉ Set.range g)
    by_contra H
    exact hn (twTerm_support k hh c lam χ x n H)
  refine ⟨(hginj.summable_iff hzero).1 ?_, ?_⟩
  · exact (hre.div_const _).congr fun (m : ℕ) => (hcomp m).symm
  · rw [← tsum_mul_left]
    have hsupp : Function.support (fun (n : ℕ) => x ^ (k / 2).toNat * twTerm k hh c lam χ x n)
        ⊆ Set.range g := by
      intro (n : ℕ) (hn : x ^ (k / 2).toNat * twTerm k hh c lam χ x n ≠ 0)
      exact twTerm_support k hh c lam χ x n (right_ne_zero_of_mul hn)
    rw [← hginj.tsum_eq hsupp, ← tsum_mul_left, Complex.re_tsum (hG.mul_left _)]
    exact tsum_congr fun (m : ℕ) => twTerm_reindex k hk hk2 hh hpos c lam χ hχm x hx m

/-! ### The identity `x^{m₀} g_{f,P}(x) = u · U(x)` (3.1) -/

/-- **The substitution (3.1).** For coefficients given by the formula of `NewformInputs`, and a
completely multiplicative `χ` bounded by `1`, `x^{m₀} g(x) = u · U_χ(x)` for `x > 0`, with
`u_{jl} = χ(h_{jl}) h_{jl}^{-m₀} c_{jl}`. -/
theorem twist_eq_dirComb (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) {m : ℕ} (A : ArithData m)
    (C K : Fin m → ℝ)
    (hlam : ∀ (j : Fin m) (n : ℕ), 1 ≤ n → ‖A.lam j n‖ ≤ C j * (n : ℝ) ^ K j)
    (r : Fin m → ℕ) (h : (j : Fin m) → Fin (r j) → ℕ)
    (hh : ∀ (j : Fin m) (l : Fin (r j)), 0 < h j l)
    (c : (j : Fin m) → Fin (r j) → ℂ) (a : ℕ → ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → a n =
        ∑ j : Fin m, ∑ l : Fin (r j), if h j l ∣ n then
          (c j l * A.lam j (n / h j l)).re * ((n / h j l : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)
        else 0)
    (χ : ℕ → ℤ) (hχ : ∀ n : ℕ, |((χ n : ℤ) : ℝ)| ≤ 1)
    (hχm : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (x : ℝ) (hx : 0 < x) :
    x ^ (k / 2).toNat * twistOnAxis a χ x =
      dirComb A (newformKernels k r h)
        (fun (j : Fin m) (l : Fin (r j)) => uCoef k (h j l) χ (c j l)) χ x := by
  have hS : ∀ (j : Fin m) (l : Fin (r j)),
      Summable (twTerm k (h j l) (c j l) (A.lam j) χ x) ∧
        x ^ (k / 2).toNat * ∑' (n : ℕ), twTerm k (h j l) (c j l) (A.lam j) χ x n =
          (uCoef k (h j l) χ (c j l) * ∑' (n : ℕ), ksTerm k (h j l) (A.lam j) χ x n).re :=
    fun (j : Fin m) (l : Fin (r j)) => tsum_twTerm k hk hk2 (h j l) (hh j l) (c j l) (A.lam j)
      χ hχm x hx (summable_ksTerm k (h j l) (hh j l) (A.lam j) (C j) (K j) (hlam j) χ hχ x hx)
  have e1 : twistOnAxis a χ x = ∑' (n : ℕ), ∑ j : Fin m, ∑ l : Fin (r j),
      twTerm k (h j l) (c j l) (A.lam j) χ x n := by
    unfold twistOnAxis
    refine tsum_congr fun (n : ℕ) => ?_
    rw [ha (n + 1) (by omega)]
    simp only [Finset.sum_mul]
    rfl
  rw [e1, Summable.tsum_finsetSum fun (j : Fin m) (_ : j ∈ Finset.univ) =>
    summable_sum fun (l : Fin (r j)) (_ : l ∈ Finset.univ) => (hS j l).1, Finset.mul_sum]
  unfold dirComb
  refine Finset.sum_congr rfl fun (j : Fin m) (_ : j ∈ Finset.univ) => ?_
  rw [Summable.tsum_finsetSum fun (l : Fin (r j)) (_ : l ∈ Finset.univ) => (hS j l).1,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun (l : Fin (r j)) (_ : l ∈ Finset.univ) => ?_
  exact (hS j l).2

/-! ### The infimum over forms dominates the infimum over directions -/

lemma m0_ge_one (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) : 1 ≤ (k / 2).toNat := by
  obtain ⟨(t : ℤ), rfl⟩ := hk
  omega

/-- For a prime `p > max h` and any set of positive reals, the infimum over nonzero real cusp
forms of the counts of `g_{f,p}` is at least the infimum over nonzero directions of the counts of
`u · U_{χ_p}`. -/
theorem iInf_le_iInf (N : ℕ) (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) {m : ℕ} (A : ArithData m)
    (hA : A.Hyp) (r : Fin m → ℕ) (h : (j : Fin m) → Fin (r j) → ℕ)
    (hh : ∀ (j : Fin m) (l : Fin (r j)), 0 < h j l)
    (hrep : ∀ f ∈ realCuspForms N k, ∃ c : (j : Fin m) → Fin (r j) → ℂ,
      (∀ j : Fin m, A.isReal j → ∀ l : Fin (r j), (c j l).im = 0) ∧
      ∀ n : ℕ, 1 ≤ n → (LocalSigns.fourierCoeff f n).re =
        ∑ j : Fin m, ∑ l : Fin (r j), if h j l ∣ n then
          (c j l * A.lam j (n / h j l)).re * ((n / h j l : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)
        else 0)
    (p : ℕ) (hp : p.Prime) (hlt : ∀ (j : Fin m) (l : Fin (r j)), h j l < p) (I : Set ℝ)
    (hI : I ⊆ Ioi 0) :
    (⨅ (u : (j : Fin m) → Fin ((newformKernels k r h).r j) → ℂ)
        (_ : u ∈ directions A (newformKernels k r h) ∧ u ≠ 0),
        signChanges (dirComb A (newformKernels k r h) u fun (n : ℕ) => jacobiSym (n : ℤ) p) I) ≤
      ⨅ (f) (_ : f ∈ realCuspForms N k ∧ f ≠ 0),
        signChanges (twistOnAxis (fun (n : ℕ) => (LocalSigns.fourierCoeff f n).re)
          fun (n : ℕ) => jacobiSym (n : ℤ) p) I := by
  choose C K hCK using LamPoly.lamPolyBound m A hA
  refine le_iInf₂ fun (f : CuspForm ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)) k) (hf : f ∈ realCuspForms N k ∧ f ≠ 0) => ?_
  obtain ⟨(hfR : f ∈ realCuspForms N k), (hf0 : f ≠ 0)⟩ := hf
  obtain ⟨(c : (j : Fin m) → Fin (r j) → ℂ), hcR, hcf⟩ := hrep f hfR
  set χ : ℕ → ℤ := fun (n : ℕ) => jacobiSym (n : ℤ) p with hχdef
  set u : (j : Fin m) → Fin ((newformKernels k r h).r j) → ℂ :=
    fun (j : Fin m) (l : Fin (r j)) => uCoef k (h j l) χ (c j l) with hudef
  have hmem : u ∈ directions A (newformKernels k r h) := by
    intro (j : Fin m) (hj : A.isReal j) (l : Fin (r j))
    show (uCoef k (h j l) χ (c j l)).im = 0
    unfold uCoef
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hcR j hj l]
    ring
  have hne : u ≠ 0 := by
    intro H
    apply hf0
    have hc0 : ∀ (j : Fin m) (l : Fin (r j)), c j l = 0 := by
      intro (j : Fin m) (l : Fin (r j))
      have h1 : uCoef k (h j l) χ (c j l) = 0 := congrFun (congrFun H j) l
      unfold uCoef at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exfalso
        rw [Complex.ofReal_eq_zero] at h2
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact jacobi_ne_zero p (h j l) hp (hh j l) (hlt j l) (by exact_mod_cast h3)
        · exact (Real.rpow_pos_of_pos (by exact_mod_cast hh j l) _).ne' h3
      · exact h2
    refine eq_zero_of_re N k f hfR fun (n : ℕ) (hn : 1 ≤ n) => ?_
    rw [hcf n hn]
    simp [hc0]
  refine (iInf₂_le u ⟨hmem, hne⟩).trans_eq ?_
  calc signChanges (dirComb A (newformKernels k r h) u χ) I
      = signChanges (fun (x : ℝ) => x ^ (k / 2).toNat *
          twistOnAxis (fun (n : ℕ) => (LocalSigns.fourierCoeff f n).re) χ x) I :=
        Theorem12.signChanges_eqOn fun (x : ℝ) (hx : x ∈ I) =>
          (twist_eq_dirComb k hk hk2 A C K hCK r h hh c _ hcf χ
            (fun (n : ℕ) => jacobi_abs_le_one p n) (fun (a b : ℕ) => jacobi_mul p a b) x
            (hI hx)).symm
    _ = signChanges (twistOnAxis (fun (n : ℕ) => (LocalSigns.fourierCoeff f n).re) χ) I :=
        signChanges_mul_pos fun (x : ℝ) (hx : x ∈ I) => pow_pos (hI hx) _

/-! ### Samples -/

/-- If `Z ≤ Z'` eventually on the samples and `Z → ∞` in probability, so does `Z'`. -/
lemma tendstoInProbTop_mono_mem {S : ℝ → Finset ℤ} {Z Z' : ℝ → ℤ → ℕ∞}
    (hle : ∀ᶠ (X : ℝ) in atTop, ∀ D : ℤ, D ∈ S X → Z X D ≤ Z' X D)
    (hZ : TendstoInProbTop S Z) : TendstoInProbTop S Z' := by
  intro (B : ℕ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hZ B)
    (Eventually.of_forall fun (X : ℝ) => ?_) ?_
  · unfold proportion
    positivity
  · filter_upwards [hle] with (X : ℝ) (hX : ∀ D : ℤ, D ∈ S X → Z X D ≤ Z' X D)
    exact Theorem12.proportion_mono (S X) fun (D : ℤ) (hD : D ∈ S X)
      (hB : Z' X D ≤ (B : ℕ∞)) => (hX D hD).trans hB

/-- A prime-sample point at size `X` is a prime `P` with `X < P ≤ 2X`. -/
lemma prime_of_mem {M a : ℕ} {hM : 0 < M} {ha : Nat.Coprime a M} {X : ℝ} {P : ℤ}
    (hP : P ∈ (Sample.prime M a hM ha).points X) :
    P.toNat.Prime ∧ ((P.toNat : ℕ) : ℝ) = (P : ℝ) ∧ X < (P : ℝ) ∧ (P : ℝ) ≤ 2 * X := by
  simp only [Sample.points, Finset.mem_filter, Finset.mem_Icc] at hP
  obtain ⟨⟨(h0 : 0 ≤ P), -⟩, (hpr : P.toNat.Prime), (h1 : X < (P : ℝ)), (h2 : (P : ℝ) ≤ 2 * X),
    -⟩ := hP
  have e : ((P.toNat : ℕ) : ℝ) = (P : ℝ) := by
    have e' : (((P.toNat : ℕ) : ℤ) : ℝ) = (P : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h0)
    rwa [Int.cast_natCast] at e'
  exact ⟨hpr, e, h1, h2⟩

lemma le_sum_sum {m : ℕ} {r : Fin m → ℕ} (h : (j : Fin m) → Fin (r j) → ℕ) (j : Fin m)
    (l : Fin (r j)) : h j l ≤ ∑ j' : Fin m, ∑ l' : Fin (r j'), h j' l' :=
  (Finset.single_le_sum (f := fun (l' : Fin (r j)) => h j l')
      (fun (l' : Fin (r j)) (_ : l' ∈ Finset.univ) => Nat.zero_le _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun (j' : Fin m) => ∑ l' : Fin (r j'), h j' l')
      (fun (j' : Fin m) (_ : j' ∈ Finset.univ) => Nat.zero_le _) (Finset.mem_univ j))

end Theorem11

open Theorem11

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1 from Theorem 2.1, under `NewformInputsAll`.** -/
theorem theorem_1_1 (h21 : Theorem_2_1) (hnf : NewformInputsAll) : Theorem_1_1 := by
  intro (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (N : ℕ) (hN : 0 < N)
    (_hex : ∃ f ∈ realCuspForms N k, f ≠ 0) (M : ℕ) (a : ℕ) (hM : 0 < M)
    (ha : Nat.Coprime a M) (T : ℝ → ℝ) (hT : Admissible T) (c : ℝ) (d : ℝ) (hc : 0 < c)
    (hcd : c < d)
  obtain ⟨(m : ℕ), (A : ArithData m), (r : Fin m → ℕ), (h : (j : Fin m) → Fin (r j) → ℕ), hA, hκ,
    hr, hh, hinj, hrep⟩ := hnf k hk hk2 N hN
  have hW : (newformKernels k r h).Hyp A :=
    newformKernelsHyp m A (newformKernels k r h) (k / 2).toNat h (m0_ge_one k hk hk2)
      hr hh hinj hκ (fun (j : Fin m) (l : Fin (r j)) (y : ℝ) => rfl)
      (fun (j : Fin m) (l : Fin (r j)) => rfl)
  have h27 := (h21 m A (newformKernels k r h) hA hW (Sample.prime M a hM ha)).1 T hT c d hc hcd
  refine tendstoInProbTop_mono_mem ?_ h27
  filter_upwards [eventually_ge_atTop ((∑ j : Fin m, ∑ l : Fin (r j), h j l : ℕ) : ℝ)] with
    (X : ℝ) (hX : ((∑ j : Fin m, ∑ l : Fin (r j), h j l : ℕ) : ℝ) ≤ X) (P : ℤ)
    (hP : P ∈ (Sample.prime M a hM ha).points X)
  obtain ⟨(hpr : P.toNat.Prime), (e : ((P.toNat : ℕ) : ℝ) = (P : ℝ)), (h1 : X < (P : ℝ)), -⟩ :=
    prime_of_mem hP
  have hlt : ∀ (j : Fin m) (l : Fin (r j)), h j l < P.toNat := by
    intro (j : Fin m) (l : Fin (r j))
    have h2 : ((h j l : ℕ) : ℝ) ≤ ((∑ j : Fin m, ∑ l : Fin (r j), h j l : ℕ) : ℝ) := by
      exact_mod_cast le_sum_sum h j l
    have h3 : ((h j l : ℕ) : ℝ) < ((P.toNat : ℕ) : ℝ) := by rw [e]; linarith
    exact_mod_cast h3
  exact iInf_le_iInf N k hk hk2 A hA r h hh hrep P.toNat hpr hlt (windowI c d (T X))
    fun (x : ℝ) (hx : x ∈ windowI c d (T X)) => Theorem12.windowI_pos hx

/-! ### Corollary 1.3 (i) -/

namespace Theorem11

open Corollary13

/-- With `T₋ = 2L^α`, `T₊ = L^β/2`, `L = log X`, and `X < q ≤ 2X`, `X ≥ 2`: the window
`(e^{-T₊}, e^{-T₋})` of (2.8) lies in `(log q)^α < -log x < (log q)^β`. -/
lemma window_subset {α β X q : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hX : 2 ≤ X)
    (hXq : X < q) (hq : q ≤ 2 * X) :
    Ioo (exp (-Tp β X)) (exp (-Tm α X)) ⊆
      {x : ℝ | log q ^ α < -log x ∧ -log x < log q ^ β ∧ 0 < x} := by
  intro (x : ℝ) (hx : x ∈ Ioo (exp (-Tp β X)) (exp (-Tm α X)))
  obtain ⟨(h1 : exp (-Tp β X) < x), (h2 : x < exp (-Tm α X))⟩ := hx
  have hx0 : 0 < x := lt_trans (exp_pos _) h1
  obtain ⟨(s1 : log q ^ α ≤ 2 ^ α * log X ^ α), (s2 : 2 ^ α * log X ^ α ≤ Tm α X),
    (s3 : 2 * Tp β X ≤ log q ^ β)⟩ := scale_bounds hα hα1 hβ hX hXq hq
  have hTp0 : 0 ≤ Tp β X := Tp_nonneg β (by linarith)
  have l1 : log x < -Tm α X := by
    have h3 := Real.log_lt_log hx0 h2
    rwa [Real.log_exp] at h3
  have l2 : -Tp β X < log x := by
    have h3 := Real.log_lt_log (exp_pos _) h1
    rwa [Real.log_exp] at h3
  exact ⟨by linarith, by linarith, hx0⟩

/-- Each multiple of `log log q` is eventually bounded, for `X < q ≤ 2X`, by a multiple of
`log(T₊/T₋) = (β - α) log log X - log 4`. -/
lemma norm_compare {α β : ℝ} (hαβ : α < β) (B : ℝ) :
    ∃ B' : ℝ, ∀ᶠ (X : ℝ) in atTop, ∀ q : ℝ, X < q → q ≤ 2 * X →
      B * log (log q) ≤ B' * log (Tp β X / Tm α X) := by
  set M : ℝ := max B 0 with hM
  refine ⟨2 * M / (β - α), ?_⟩
  have hK : ∀ᶠ (X : ℝ) in atTop, log 2 + 2 * log 4 / (β - α) ≤ log (log X) :=
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop _
  filter_upwards [hK, eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 1] with
    (X : ℝ) (hKX : log 2 + 2 * log 4 / (β - α) ≤ log (log X)) (hX : 2 ≤ X) (hL1 : 1 ≤ log X)
    (q : ℝ) (hq1 : X < q) (hq2 : q ≤ 2 * X)
  obtain ⟨(hL : 0 < log X), (hLq : log X < log q), (hq2L : log q ≤ 2 * log X)⟩ :=
    log_bounds hX hq1 hq2
  have hllq : log (log q) ≤ log 2 + log (log X) := by
    rw [← Real.log_mul (by norm_num) hL.ne']
    exact Real.log_le_log (by linarith) hq2L
  have hllq0 : 0 ≤ log (log q) := Real.log_nonneg (by linarith)
  rw [log_ratio_eq α β (by linarith)]
  have hM0 : 0 ≤ M := le_max_right B 0
  have hBM : B ≤ M := le_max_left B 0
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have e : 2 * M / (β - α) * ((β - α) * log (log X) - log 4) =
      2 * M * log (log X) - M * (2 * log 4 / (β - α)) := by
    field_simp
  rw [e]
  have h1 : B * log (log q) ≤ M * log (log q) := mul_le_mul_of_nonneg_right hBM hllq0
  have h2 : M * log (log q) ≤ M * (log 2 + log (log X)) := mul_le_mul_of_nonneg_left hllq hM0
  have h3 : M * (log 2 + 2 * log 4 / (β - α)) ≤ M * log (log X) :=
    mul_le_mul_of_nonneg_left hKX hM0
  nlinarith

end Theorem11

/-- **Corollary 1.3 (i) from Theorem 2.1, under `NewformInputsAll`.** -/
theorem corollary_1_3_cusp (h21 : Theorem_2_1) (hnf : NewformInputsAll) : Corollary_1_3_cusp := by
  intro (α : ℝ) (β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (k : ℤ) (hk : Even k)
    (hk2 : 2 ≤ k) (N : ℕ) (hN : 0 < N) (_hex : ∃ f ∈ realCuspForms N k, f ≠ 0) (M : ℕ) (a : ℕ)
    (hM : 0 < M) (ha : Nat.Coprime a M)
  obtain ⟨(m : ℕ), (A : ArithData m), (r : Fin m → ℕ), (h : (j : Fin m) → Fin (r j) → ℕ), hA, hκ,
    hr, hh, hinj, hrep⟩ := hnf k hk hk2 N hN
  have hW : (newformKernels k r h).Hyp A :=
    newformKernelsHyp m A (newformKernels k r h) (k / 2).toNat h (m0_ge_one k hk hk2)
      hr hh hinj hκ (fun (j : Fin m) (l : Fin (r j)) (y : ℝ) => rfl)
      (fun (j : Fin m) (l : Fin (r j)) => rfl)
  obtain ⟨(hTm : Tendsto (Corollary13.Tm α) atTop atTop),
    (hTp : ∀ᶠ (X : ℝ) in atTop, Corollary13.Tp β X ≤ log X / log (log X) ^ 2),
    (hratio : Tendsto (fun (X : ℝ) => Corollary13.Tp β X / Corollary13.Tm α X) atTop atTop)⟩ :=
    Corollary13.scales hα hαβ hβ
  have h28 := (h21 m A (newformKernels k r h) hA hW (Sample.prime M a hM ha)).2
    (Corollary13.Tm α) (Corollary13.Tp β) hTm hTp hratio
  refine Corollary13.tendstoInProbTopDiv_mono ?_ ?_ h28
  · filter_upwards [eventually_ge_atTop
      (max 2 ((∑ j : Fin m, ∑ l : Fin (r j), h j l : ℕ) : ℝ))] with
      (X : ℝ) (hX : max 2 ((∑ j : Fin m, ∑ l : Fin (r j), h j l : ℕ) : ℝ) ≤ X) (P : ℤ)
      (hP : P ∈ (Sample.prime M a hM ha).points X)
    obtain ⟨(hpr : P.toNat.Prime), (e : ((P.toNat : ℕ) : ℝ) = (P : ℝ)), (h1 : X < (P : ℝ)),
      (h2 : (P : ℝ) ≤ 2 * X)⟩ := prime_of_mem hP
    have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
    have hlt : ∀ (j : Fin m) (l : Fin (r j)), h j l < P.toNat := by
      intro (j : Fin m) (l : Fin (r j))
      have h3 : ((h j l : ℕ) : ℝ) ≤ ((∑ j : Fin m, ∑ l : Fin (r j), h j l : ℕ) : ℝ) := by
        exact_mod_cast le_sum_sum h j l
      have h4 : ((∑ j : Fin m, ∑ l : Fin (r j), h j l : ℕ) : ℝ) ≤ X :=
        le_trans (le_max_right _ _) hX
      have h5 : ((h j l : ℕ) : ℝ) < ((P.toNat : ℕ) : ℝ) := by rw [e]; linarith
      exact_mod_cast h5
    refine le_trans (iInf₂_mono fun (u : (j : Fin m) → Fin ((newformKernels k r h).r j) → ℂ)
      (_ : u ∈ directions A (newformKernels k r h) ∧ u ≠ 0) => signChanges_mono
        (window_subset hα (hαβ.trans hβ) (hα.trans hαβ) hX2 h1 h2)) ?_
    exact iInf_le_iInf N k hk hk2 A hA r h hh hrep P.toNat hpr hlt _
      fun (x : ℝ) (hx : x ∈ {x : ℝ | log (P : ℝ) ^ α < -log x ∧ -log x < log (P : ℝ) ^ β ∧
        0 < x}) => hx.2.2
  · intro (B : ℝ)
    obtain ⟨(B' : ℝ), (hB' : ∀ᶠ (X : ℝ) in atTop, ∀ q : ℝ, X < q → q ≤ 2 * X →
      B * log (log q) ≤ B' * log (Corollary13.Tp β X / Corollary13.Tm α X))⟩ :=
      norm_compare hαβ B
    refine ⟨B', ?_⟩
    filter_upwards [hB'] with (X : ℝ) (hX : ∀ q : ℝ, X < q → q ≤ 2 * X →
      B * log (log q) ≤ B' * log (Corollary13.Tp β X / Corollary13.Tm α X)) (P : ℤ)
      (hP : P ∈ (Sample.prime M a hM ha).points X)
    obtain ⟨-, -, (h1 : X < (P : ℝ)), (h2 : (P : ℝ) ≤ 2 * X)⟩ := prime_of_mem hP
    exact hX (P : ℝ) h1 h2

end

end LocalSigns
