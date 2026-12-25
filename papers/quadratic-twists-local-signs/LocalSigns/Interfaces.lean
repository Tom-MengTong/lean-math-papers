import LocalSigns.Statements

/-!
# Interfaces for the rest of stage 1

Statements, as `Prop`-valued definitions, of the stage-1 results of the paper that are
proved in separate files, so that the files can be written independently:

* `Kronecker_primeDisc`, `Lemma_4_1` (§4.1, the two auxiliary measures): `Sampling.lean`;
* `Lemma_4_2`, `Proposition_4_3` (§4.2–§4.3): `MeanSquare.lean`, assuming only the bounds of
  `IsAuxMeasure`;
* `MellinContAnalytic`, `AdaptedBasis`, `NewformKernelsHyp` (§2.2–§2.3, §3.1): `MellinOrder.lean`;
* `SharpSmooth.arithHyp` (the relations (2.2) for `λ = 1`, §3.3): `ZetaOrth.lean`, stated
  there directly as `ArithData.Hyp SharpSmooth.A1`.

Every bound variable has an explicit type.
-/

namespace LocalSigns

open Real Filter Topology Set Asymptotics Classical
open scoped ENNReal

noncomputable section

/-! ## §4.1: auxiliary measures -/

/-- All integers `D` with `X < |D| ≤ 2X` (§4.1: "`D` ranges over all integers"). -/
def auxRange (X : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter fun D : ℤ => X < |D| ∧ (|D| : ℝ) ≤ 2 * X

/-- A probability weight on `auxRange X` satisfying (4.1) with implied constant `C₀`:
`|E χ_D(n)| ≤ C₀ n L X^{-9/10}` for every nonsquare `n ≥ 1`, and
`P(p ∣ D) ≤ 1/p + C₀ L X^{-9/10}` for every prime `p`, with `L = log X`. -/
def IsAuxMeasure (X C₀ : ℝ) (w : ℤ → ℝ) : Prop :=
  (∀ D : ℤ, 0 ≤ w D) ∧ (∀ D : ℤ, D ∉ auxRange X → w D = 0) ∧
  (∑ D ∈ auxRange X, w D) = 1 ∧
  (∀ n : ℕ, 1 ≤ n → ¬ IsSquare n →
    |∑ D ∈ auxRange X, w D * (kronecker D n : ℝ)| ≤
      C₀ * (n : ℝ) * Real.log X * X ^ (-(9 / 10 : ℝ))) ∧
  (∀ p : ℕ, p.Prime →
    (∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D), w D) ≤
      1 / (p : ℝ) + C₀ * Real.log X * X ^ (-(9 / 10 : ℝ)))

/-- The integer attached to a sample point (§4.1): `P* = (-1)^{(P-1)/2} P` for a prime `P`,
and `D` itself for a discriminant. -/
def Sample.toAux : Sample → ℤ → ℤ
  | .prime .., P => if P % 4 = 1 then P else -P
  | .disc _, D => D

/-- Quadratic reciprocity in the form used in §4.1: for an odd prime `P` and `n ≥ 1`,
`(P*/n) = (n/P)`. -/
def Kronecker_primeDisc : Prop :=
  ∀ P : ℕ, P.Prime → P ≠ 2 → ∀ n : ℕ, 1 ≤ n →
    kronecker (if (P : ℤ) % 4 = 1 then (P : ℤ) else -(P : ℤ)) n = jacobiSym (n : ℤ) P

/-- **Lemma 4.1.** For each sample there are constants `C₀, C₁` and, for all large `X`, a
probability weight `w` on `auxRange X` satisfying (4.1), such that the probability of any event
of the original (uniform) sample is at most `C₁` times the `w`-probability of its image under
`Sample.toAux`. The constants may depend on the sample, in particular on the residue class. -/
def Lemma_4_1 : Prop :=
  ∀ s : Sample, ∃ C₀ C₁ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ w : ℤ → ℝ, IsAuxMeasure X C₀ w ∧
    ∀ E : Finset ℤ, E ⊆ s.points X →
      ((E.card : ℝ) / ((s.points X).card : ℝ)) ≤ C₁ * ∑ D ∈ E.image s.toAux, w D

/-! ## §4.2–§4.3: mean square estimates under an auxiliary measure -/

/-- The `J`-fold divisor function `d_J(n)`. -/
def divisorFn (J n : ℕ) : ℕ := ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ J) n

/-- **Lemma 4.2.** For fixed `J ≥ 1` and `C₀`, there are `C_J, K_J` such that for large `X`,
every weight `w` satisfying (4.1) with constant `C₀`, every `V ≤ X^{1/20}`, `A ≥ 0` and
coefficients `|c_n| ≤ A d_J(n) n^{-1/2}`:
`E|∑_{n ≤ V} c_n χ_D(n)|² ≤ K_J A² L^{C_J}`, and the contribution of the pairs `(m, n)` with
`mn` not a square is at most `K_J A² X^{-9/10} V³ L^{2J+1}` in absolute value. -/
def Lemma_4_2 : Prop :=
  ∀ (J : ℕ), 1 ≤ J → ∀ C₀ : ℝ, ∃ CJ KJ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ w : ℤ → ℝ,
    IsAuxMeasure X C₀ w → ∀ V : ℕ, (V : ℝ) ≤ X ^ (1 / 20 : ℝ) → ∀ A : ℝ, 0 ≤ A →
    ∀ c : ℕ → ℂ, (∀ n : ℕ, ‖c n‖ ≤ A * (divisorFn J n : ℝ) / Real.sqrt (n : ℝ)) →
      (∑ D ∈ auxRange X, w D * ‖∑ n ∈ Finset.Icc 1 V, c n * (kronecker D n : ℂ)‖ ^ 2) ≤
          KJ * A ^ 2 * Real.log X ^ CJ ∧
      ‖∑ m ∈ Finset.Icc 1 V, ∑ n ∈ (Finset.Icc 1 V).filter (fun n : ℕ => ¬ IsSquare (m * n)),
          c m * (starRingEnd ℂ) (c n) *
            ∑ D ∈ auxRange X, (w D : ℂ) * ((kronecker D m * kronecker D n : ℤ) : ℂ)‖ ≤
        KJ * A ^ 2 * X ^ (-(9 / 10 : ℝ)) * (V : ℝ) ^ (3 : ℕ) * Real.log X ^ (2 * J + 1 : ℕ)

/-- `∑_{n=1}^{Y} f(n) χ_D(n) n^{-1/2-s}`: the polynomials `D_λ`, `B_λ` of §4.3. -/
def dirPoly (Y : ℕ) (f : ℕ → ℂ) (D : ℤ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 Y, f n * (kronecker D n : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + s)

/-- `ρ` is the Dirichlet inverse of `λ` on `n ≥ 1`. -/
def IsDirichletInverse (lam ρ : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∑ d ∈ n.divisors, lam d * ρ (n / d)) = if n = 1 then 1 else 0

/-- The cutoff `Y = exp(L/√(log L))` of (4.4), as an integer part. -/
def cutoffY (X : ℝ) : ℕ := ⌊Real.exp (Real.log X / Real.sqrt (Real.log (Real.log X)))⌋₊

/-- **Proposition 4.3.** For fixed arithmetic data satisfying (2.1)–(2.2), an index `j`, the
Dirichlet inverse `ρ` of `λ_j` and a constant `C₀`, there are `C, K` such that for large `X`,
all `1 ≤ T ≤ L/(log L)²` (with `a = 1/T`), every weight satisfying (4.1) with constant `C₀`, and
every real `t`: `E |D_λ(a(1+it)) B_λ(a)|² ≤ K (2+|t|)^C`. -/
def Proposition_4_3 : Prop :=
  ∀ (m : ℕ) (A : ArithData m), A.Hyp → ∀ (j : Fin m) (ρ : ℕ → ℂ), IsDirichletInverse (A.lam j) ρ →
    ∀ C₀ : ℝ, ∃ C K X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ T : ℝ, 1 ≤ T →
      T ≤ Real.log X / Real.log (Real.log X) ^ (2 : ℕ) → ∀ w : ℤ → ℝ, IsAuxMeasure X C₀ w →
      ∀ t : ℝ,
        (∑ D ∈ auxRange X, w D *
          ‖dirPoly (cutoffY X) (A.lam j) D (((1 / T : ℝ) : ℂ) * (1 + (t : ℂ) * Complex.I)) *
            dirPoly (cutoffY X) ρ D ((1 / T : ℝ) : ℂ)‖ ^ 2) ≤ K * (2 + |t|) ^ C

/-! ## §2.2–§2.3: the Mellin transforms of the kernels -/

/-- The hypotheses of §2.2 on the kernels without the threshold (2.6). -/
structure KernelData.AnalyticHyp {m : ℕ} (W : KernelData m) : Prop where
  pos : ∀ j : Fin m, 0 < W.r j
  locBdd : ∀ (j : Fin m) (l : Fin (W.r j)) (a b : ℝ), 0 < a →
    ∃ C : ℝ, ∀ y ∈ Icc a b, |W.K j l y| ≤ C
  pwc : ∀ (j : Fin m) (l : Fin (W.r j)), PiecewiseContinuousOnPos (W.K j l)
  atZero : ∀ (j : Fin m) (l : Fin (W.r j)), ∃ ε : ℝ, 0 < ε ∧
    (fun y : ℝ => W.K j l y - W.K0 j l) =O[𝓝[>] 0] fun y : ℝ => y ^ ε
  atTop : ∀ (j : Fin m) (l : Fin (W.r j)) (B : ℝ), 0 < B →
    (W.K j l) =O[atTop] fun y : ℝ => y ^ (-B)
  indep : ∀ (j : Fin m) (c : Fin (W.r j) → ℝ),
    (W.comb j c =ᵐ[MeasureTheory.volume.restrict (Ioi 0)] 0) → c = 0

lemma KernelData.Hyp.toAnalyticHyp {m : ℕ} {A : ArithData m} {W : KernelData m}
    (h : W.Hyp A) : W.AnalyticHyp :=
  ⟨h.pos, h.locBdd, h.pwc, h.atZero, h.atTop, h.indep⟩

/-- §2.2: for a single kernel with the conditions of §2.2, the Mellin transform of
`K - K₀ 1_{(0,1]}` is analytic at `0`; so `𝓜K = 𝓜(K - K₀ 1_{(0,1]}) + K₀/s` continues past `0`
with at most a simple pole. -/
def MellinContAnalytic : Prop :=
  ∀ (K : ℝ → ℝ) (K0 : ℝ),
    (∀ a b : ℝ, 0 < a → ∃ C : ℝ, ∀ y ∈ Icc a b, |K y| ≤ C) →
    PiecewiseContinuousOnPos K →
    (∃ ε : ℝ, 0 < ε ∧ (fun y : ℝ => K y - K0) =O[𝓝[>] 0] fun y : ℝ => y ^ ε) →
    (∀ B : ℝ, 0 < B → K =O[atTop] fun y : ℝ => y ^ (-B)) →
    AnalyticAt ℂ
      (mellin fun y : ℝ => ((K y - K0 * (Ioc (0 : ℝ) 1).indicator 1 y : ℝ) : ℂ)) 0

/-- **The adapted basis (2.9).** For each `j` there is a basis `b 0, …, b (r-1)` of the
coefficient space and strictly increasing integers `q 0 < ⋯ < q (r-1)` such that the continued
Mellin transform of the `l`-th basis combination is `s^{q_l}(1 + O(s))` near `0`. -/
def AdaptedBasis : Prop :=
  ∀ (m : ℕ) (W : KernelData m), W.AnalyticHyp → ∀ j : Fin m,
    ∃ (b : Fin (W.r j) → Fin (W.r j) → ℝ) (q : Fin (W.r j) → ℤ),
      LinearIndependent ℝ b ∧ StrictMono q ∧
      ∀ l : Fin (W.r j), ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 1 ∧
        W.mellinCont j (b l) =ᶠ[𝓝[≠] 0] fun s : ℂ => s ^ q l * g s

/-- **The kernels of Theorem 1.1** (§3.1): for an integer `m₀ ≥ 1` and distinct positive
integers `h`, the kernels `K_h(y) = (hy)^{m₀} e^{-hy}` with `K₀ = 0` satisfy all the kernel
hypotheses of Theorem 2.1 whenever every `κ_j ≤ 1`. -/
def NewformKernelsHyp : Prop :=
  ∀ (m : ℕ) (A : ArithData m) (W : KernelData m) (m₀ : ℕ) (h : (j : Fin m) → Fin (W.r j) → ℕ),
    1 ≤ m₀ → (∀ j : Fin m, 0 < W.r j) → (∀ (j : Fin m) (l : Fin (W.r j)), 0 < h j l) →
    (∀ j : Fin m, Function.Injective (h j)) → (∀ j : Fin m, A.κ j ≤ 1) →
    (∀ (j : Fin m) (l : Fin (W.r j)) (y : ℝ),
      W.K j l y = ((h j l : ℝ) * y) ^ m₀ * Real.exp (-((h j l : ℝ) * y))) →
    (∀ (j : Fin m) (l : Fin (W.r j)), W.K0 j l = 0) →
    W.Hyp A

end

end LocalSigns
