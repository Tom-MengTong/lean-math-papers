import LocalSigns.SignChanges

/-!
# Local sign changes of quadratic twists of cusp forms and character sums

This file defines the samples and the statements of Theorems 1.1, 1.2, 2.1
and Corollary 1.3. For the proofs see `Main.lean` and `LocalHecke.lean`.
The cusp-form results take `NewformInputsLocalAll` as an explicit hypothesis.
-/

namespace LocalSigns

noncomputable section

open Real Filter Topology Set Classical
open scoped ENNReal MatrixGroups

/-! ## Characters -/

/-- The Kronecker symbol `(D/n)` for `n ≥ 1`, and `0` at `n = 0`. It is completely
multiplicative in `n`: at `2` it is `0` for even `D` and `χ₈(D)` for odd `D` (that is `1` for
`D ≡ ±1` and `-1` for `D ≡ ±3 mod 8`); on the odd part of `n` it is the Jacobi symbol. -/
def kronecker (D : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    (if Even D then 0 else ZMod.χ₈ (D : ZMod 8)) ^ (n.factorization 2) *
      jacobiSym D (n / 2 ^ n.factorization 2)

/-- Fundamental discriminants: `D ≠ 1` squarefree with `D ≡ 1 mod 4`, or `D = 4m` with `m`
squarefree and `m ≡ 2, 3 mod 4`. -/
def IsFundamentalDiscriminant (D : ℤ) : Prop :=
  D ≠ 1 ∧ ((D % 4 = 1 ∧ Squarefree D) ∨
    ∃ m : ℤ, D = 4 * m ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ Squarefree m)

/-! ## The two samples (§1) -/

/-- The two sampling conventions. `prime M a` is the uniform measure on primes `X < P ≤ 2X`
with `P ≡ a mod M` (`M = 1`: no restriction). `disc σ` is the uniform measure on fundamental
discriminants `X < |D| ≤ 2X`, with sign `σ`: `none` for either sign, `some true` for `D > 0`,
`some false` for `D < 0`. The manuscript states the residue-class option in Theorem 1.1; here it
is allowed wherever the prime sample is used (Theorem 1.2, Corollary 1.3, Theorem 2.1), the
reading supported by Lemma 4.1 and Appendix A. -/
inductive Sample
  | prime (M a : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M)
  | disc (σ : Option Bool)

/-- The sign condition for `disc σ`. -/
def signOK : Option Bool → ℤ → Prop
  | none, _ => True
  | some true, D => 0 < D
  | some false, D => D < 0

/-- The sample points at size `X`, as a finite set of integers (for primes, the primes
themselves). -/
def Sample.points : Sample → ℝ → Finset ℤ
  | .prime M a _ _, X => (Finset.Icc (0 : ℤ) ⌊2 * X⌋).filter fun P =>
      Nat.Prime P.toNat ∧ X < P ∧ (P : ℝ) ≤ 2 * X ∧ P % M = a % M
  | .disc σ, X => (Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter fun D =>
      IsFundamentalDiscriminant D ∧ X < |D| ∧ (|D| : ℝ) ≤ 2 * X ∧ signOK σ D

/-- The character of a sample point: `χ_P(n) = (n/P)` for primes, `χ(n) = (D/n)` for
discriminants. -/
def Sample.char : Sample → ℤ → ℕ → ℤ
  | .prime .., P, n => jacobiSym n P.toNat
  | .disc _, D, n => kronecker D n

/-- The conductor `q`: `P` for primes, `|D|` for discriminants. -/
def Sample.conductor : Sample → ℤ → ℕ
  | .prime .., P => P.toNat
  | .disc _, D => D.natAbs

/-! ## Convergence in probability on the finite uniform samples -/

/-- The proportion of points of `S` satisfying `p` (zero for the empty set). -/
def proportion (S : Finset ℤ) (p : ℤ → Prop) : ℝ :=
  ((S.filter p).card : ℝ) / S.card

/-- `Z_X → +∞` in probability under the uniform measure on `S X`. -/
def TendstoInProbTop (S : ℝ → Finset ℤ) (Z : ℝ → ℤ → ℕ∞) : Prop :=
  ∀ B : ℕ, Tendsto (fun X => proportion (S X) fun s => Z X s ≤ B) atTop (𝓝 0)

/-- `Z_X / g_X → +∞` in probability under the uniform measure on `S X`. This is meant for
normalizers `g` that are eventually positive, as in all uses here; where `B g < 0` the event
below is `{Z = 0}`. -/
def TendstoInProbTopDiv (S : ℝ → Finset ℤ) (Z : ℝ → ℤ → ℕ∞) (g : ℝ → ℤ → ℝ) : Prop :=
  ∀ B : ℝ, Tendsto (fun X => proportion (S X) fun s =>
    ((Z X s : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (B * g X s)) atTop (𝓝 0)

/-! ## Scales and windows -/

/-- (1.1): `T → ∞` and `T ≤ L/(log L)²` with `L = log X`, for all large `X`. -/
def Admissible (T : ℝ → ℝ) : Prop :=
  Tendsto T atTop atTop ∧ ∀ᶠ X in atTop, T X ≤ log X / log (log X) ^ 2

/-- `I_T = (e^{-dT}, e^{-cT})`. -/
def windowI (c d T : ℝ) : Set ℝ := Ioo (exp (-(d * T))) (exp (-(c * T)))

/-- `J_T = (e^{cT}, e^{dT})`. -/
def windowJ (c d T : ℝ) : Set ℝ := Ioo (exp (c * T)) (exp (d * T))

/-! ## Theorem 1.1: cusp forms -/

/-- The `n`-th coefficient of the period-`1` `q`-expansion. When `1` is a period of `Γ` (true
for `Γ₁(N)`), these are the Fourier coefficients `a_f(n)` in `f(z) = ∑ a_f(n) e^{2πinz}`
(`UpperHalfPlane.hasSum_qExpansion`). -/
def fourierCoeff {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : CuspForm Γ k) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 f).coeff n

/-- `S_{k,N}`: cusp forms on `Γ₁(N)` of weight `k` with real Fourier coefficients. -/
def realCuspForms (N : ℕ) (k : ℤ) :
    Set (CuspForm ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) k) :=
  {f | ∀ n, (fourierCoeff f n).im = 0}

/-- `g_{f,P}(x) = ∑_{n ≥ 1} a_f(n) χ(n) e^{-nx}` for real coefficients `a`. -/
def twistOnAxis (a : ℕ → ℝ) (χ : ℕ → ℤ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, a (n + 1) * χ (n + 1) * exp (-((n + 1 : ℝ) * x))

/-- **Theorem 1.1.** For even `k ≥ 2`, `N ≥ 1` with `S_{k,N} ≠ 0`, the prime sample (with any
fixed reduced residue class), every admissible `T` and `0 < c < d`:
`inf_{0 ≠ f ∈ S_{k,N}} Sc_{I_T}(g_{f,P}) → +∞` in probability. -/
def Theorem_1_1 : Prop :=
  ∀ (k : ℤ), Even k → 2 ≤ k → ∀ N : ℕ, 0 < N → (∃ f ∈ realCuspForms N k, f ≠ 0) →
    ∀ (M a : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M) (T : ℝ → ℝ), Admissible T →
    ∀ c d : ℝ, 0 < c → c < d →
      TendstoInProbTop (Sample.prime M a hM ha).points fun X P =>
        ⨅ (f) (_ : f ∈ realCuspForms N k ∧ f ≠ 0),
          signChanges (twistOnAxis (fun n => (fourierCoeff f n).re)
            ((Sample.prime M a hM ha).char P)) (windowI c d (T X))

/-! ## Theorem 1.2: character sums -/

/-- `S_χ(y) = ∑_{n ≤ y} χ(n)`. -/
def sharpSum (χ : ℕ → ℤ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (χ n : ℝ)

/-- `A_χ(y) = ∑_{n ≥ 1} χ(n) e^{-n/y}`. -/
def smoothSum (χ : ℕ → ℤ) (y : ℝ) : ℝ := ∑' n : ℕ, (χ (n + 1) : ℝ) * exp (-((n + 1 : ℝ) / y))

/-- **Theorem 1.2.** For either sample, every admissible `T` and `0 < c < d`:
`inf_{(u,v) ≠ 0} Sc_{J_T}(u S_χ + v A_χ) → +∞` in probability; and for `S_χ` alone the count
at integer points of `J_T` also tends to `+∞` in probability. -/
def Theorem_1_2 : Prop :=
  ∀ (s : Sample) (T : ℝ → ℝ), Admissible T → ∀ c d : ℝ, 0 < c → c < d →
    TendstoInProbTop s.points (fun X D =>
      ⨅ (uv : ℝ × ℝ) (_ : uv ≠ 0),
        signChanges (fun y => uv.1 * sharpSum (s.char D) y + uv.2 * smoothSum (s.char D) y)
          (windowJ c d (T X))) ∧
    TendstoInProbTop s.points (fun X D =>
      signChanges (sharpSum (s.char D)) (windowJ c d (T X) ∩ range ((↑) : ℕ → ℝ)))

/-! ## Corollary 1.3: wide windows -/

/-- The Fekete polynomial `F_χ(t) = ∑_{n=1}^{q-1} χ(n) tⁿ`. -/
def fekete (χ : ℕ → ℤ) (q : ℕ) : Polynomial ℝ :=
  ∑ n ∈ Finset.Ico 1 q, Polynomial.C (χ n : ℝ) * Polynomial.X ^ n

/-- The number of distinct sign-changing zeros (zeros of odd multiplicity) of a real polynomial
in a set. -/
def signChangingZeros (F : Polynomial ℝ) (W : Set ℝ) : ℕ :=
  (F.roots.toFinset.filter fun t => t ∈ W ∧ Odd (F.rootMultiplicity t)).card

/-- **Corollary 1.3.** Fix `0 < α < β < 1`.
(i) Cusp forms, prime sample: on `(log P)^α < -log x < (log P)^β` the infimum over
`0 ≠ f ∈ S_{k,N}`, divided by `log log P`, tends to `+∞` in probability.
(ii) Character sums, either sample: on `(log q)^α < log y < (log q)^β` the infimum over
`(u,v) ≠ 0`, divided by `log log q`, tends to `+∞` in probability.
(iii) Either sample: the number of distinct sign-changing zeros of `F_χ` in
`e^{-(log q)^β} < 1 - t < e^{-(log q)^α}`, divided by `log log q`, tends to `+∞` in
probability. -/
def Corollary_1_3 : Prop :=
  ∀ α β : ℝ, 0 < α → α < β → β < 1 →
    (∀ (k : ℤ), Even k → 2 ≤ k → ∀ N : ℕ, 0 < N → (∃ f ∈ realCuspForms N k, f ≠ 0) →
      ∀ (M a : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M),
        TendstoInProbTopDiv (Sample.prime M a hM ha).points
          (fun _ P => ⨅ (f) (_ : f ∈ realCuspForms N k ∧ f ≠ 0),
            signChanges (twistOnAxis (fun n => (fourierCoeff f n).re)
              ((Sample.prime M a hM ha).char P))
              {x | log (P : ℝ) ^ α < -log x ∧ -log x < log (P : ℝ) ^ β ∧ 0 < x})
          (fun _ P => log (log (P : ℝ)))) ∧
    (∀ s : Sample,
      TendstoInProbTopDiv s.points
        (fun _ D => ⨅ (uv : ℝ × ℝ) (_ : uv ≠ 0),
          signChanges (fun y => uv.1 * sharpSum (s.char D) y + uv.2 * smoothSum (s.char D) y)
            {y | log (s.conductor D : ℝ) ^ α < log y ∧ log y < log (s.conductor D : ℝ) ^ β ∧
              0 < y})
        (fun _ D => log (log (s.conductor D : ℝ)))) ∧
    (∀ s : Sample,
      TendstoInProbTopDiv s.points
        (fun _ D => (signChangingZeros (fekete (s.char D) (s.conductor D))
          {t | exp (-(log (s.conductor D : ℝ) ^ β)) < 1 - t ∧
            1 - t < exp (-(log (s.conductor D : ℝ) ^ α))} : ℕ∞))
        (fun _ D => log (log (s.conductor D : ℝ))))

/-- The sharp sum at integer points on the wide window: `Sc` of `S_χ` on the integers in
`(log q)^α < log y < (log q)^β`, divided by `log log q`, tends to `+∞` in probability.
Corollary 1.3 speaks only of "the respective infima"; its proof (§7) mentions room to take
integer parts in the sharp sum. Whether this is part of the corollary is for the manuscript's
author to say; it is stated separately and is not part of `Corollary_1_3`. -/
def Corollary_1_3_sharpIntegers : Prop :=
  ∀ α β : ℝ, 0 < α → α < β → β < 1 → ∀ s : Sample,
    TendstoInProbTopDiv s.points
      (fun _ D => signChanges (sharpSum (s.char D))
        ({y | log (s.conductor D : ℝ) ^ α < log y ∧ log y < log (s.conductor D : ℝ) ^ β ∧
          0 < y} ∩ range ((↑) : ℕ → ℝ)))
      (fun _ D => log (log (s.conductor D : ℝ)))

/-! ## Theorem 2.1: the sign transfer criterion -/

/-- `A ≃ B` (§2.1): `A - B` agrees, on the part of a neighbourhood of `0` in the right half-plane,
with a function holomorphic on that neighbourhood. -/
def HolEquivAtZero (A B : ℂ → ℂ) : Prop :=
  ∃ r > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 r) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) r, 0 < w.re → A w - B w = G w

/-- The fixed arithmetic data of §2.1: multiplicative functions `λ_j`, the real/complex
designation, the prime-power coefficients `b_j(p, ℓ)` of the logarithm of the local factors,
the bound `H` and the constants `κ_j`. -/
structure ArithData (m : ℕ) where
  lam : Fin m → ℕ → ℂ
  isReal : Fin m → Prop
  b : Fin m → ℕ → ℕ → ℂ
  H : ℕ
  κ : Fin m → ℝ

/-- The hypotheses (2.1) and (2.2) on the arithmetic data.

(2.1) is transcribed in the equivalent coefficient form `ℓ λ(p^ℓ) = ∑_{s=1}^{ℓ} b(p,s) λ(p^{ℓ-s})`
of `log ∑ λ(p^ℓ)u^ℓ = ∑ b(p,ℓ) u^ℓ/ℓ` (differentiate and multiply by `u`). -/
structure ArithData.Hyp {m : ℕ} (A : ArithData m) : Prop where
  one : ∀ j, A.lam j 1 = 1
  mult : ∀ j (a n : ℕ), Nat.Coprime a n → A.lam j (a * n) = A.lam j a * A.lam j n
  real : ∀ j, A.isReal j → ∀ n, (A.lam j n).im = 0
  bound : ∀ j (p ℓ : ℕ), p.Prime → 1 ≤ ℓ → ‖A.b j p ℓ‖ ≤ A.H
  log_factor : ∀ j (p ℓ : ℕ), p.Prime → 1 ≤ ℓ →
    (ℓ : ℂ) * A.lam j (p ^ ℓ) = ∑ s ∈ Finset.Icc 1 ℓ, A.b j p s * A.lam j (p ^ (ℓ - s))
  orth₁ : ∀ i j, HolEquivAtZero
    (fun w => ∑' p : Nat.Primes, A.b i p 1 * (starRingEnd ℂ) (A.b j p 1) / (p : ℂ) ^ (1 + w))
    (fun w => if i = j then Complex.log (1 / w) else 0)
  orth₂ : ∀ i j, HolEquivAtZero
    (fun w => ∑' p : Nat.Primes, A.b i p 1 * A.b j p 1 / (p : ℂ) ^ (1 + w))
    (fun w => if i = j ∧ A.isReal j then Complex.log (1 / w) else 0)
  orth₃ : ∀ j, HolEquivAtZero
    (fun w => ∑' p : Nat.Primes, A.b j p 2 / (p : ℂ) ^ (1 + w))
    (fun w => (A.κ j : ℂ) * Complex.log (1 / w))

/-- Piecewise continuity on `(0, ∞)`: continuity off a set of jumps that is finite on every
compact subinterval, with finite one-sided limits at the jumps. -/
def PiecewiseContinuousOnPos (K : ℝ → ℝ) : Prop :=
  ∃ E ⊆ Ioi (0 : ℝ), (∀ a b : ℝ, 0 < a → (E ∩ Icc a b).Finite) ∧
    ContinuousOn K (Ioi 0 \ E) ∧
    ∀ e ∈ E, (∃ L, Tendsto K (𝓝[<] e) (𝓝 L)) ∧ ∃ L, Tendsto K (𝓝[>] e) (𝓝 L)

/-- The kernel spaces `𝒦_j` of §2.2, each given by a basis `K j 0, …, K j (r j - 1)` of real
functions, with the values `K0 j l` of the limits at `0` in (2.3). -/
structure KernelData (m : ℕ) where
  r : Fin m → ℕ
  K : (j : Fin m) → Fin (r j) → ℝ → ℝ
  K0 : (j : Fin m) → Fin (r j) → ℝ

/-- A linear combination of the basis of `𝒦_j`, and of the corresponding limits at `0`. -/
def KernelData.comb {m : ℕ} (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ) (y : ℝ) : ℝ :=
  ∑ l, c l * W.K j l y

def KernelData.comb0 {m : ℕ} (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ) : ℝ :=
  ∑ l, c l * W.K0 j l

/-- The Mellin transform of a combination, continued past `0` by subtracting `K₀ 1_{(0,1]}`:
`𝓜K(s) = 𝓜(K - K₀ 1_{(0,1]})(s) + K₀/s`. -/
def KernelData.mellinCont {m : ℕ} (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ)
    (s : ℂ) : ℂ :=
  mellin (fun y => ((W.comb j c y - W.comb0 j c * (Ioc (0 : ℝ) 1).indicator 1 y : ℝ) : ℂ)) s +
    (W.comb0 j c : ℂ) / s

/-- The hypotheses of §2.2 on the kernels, and the threshold (2.6).

The exponent `ε` in (2.3) is a real number.

(2.6) `θ_j = q_j - κ_j/2 ≥ -1/2`, with `q_j` the least order at `0` of `𝓜K` over nonzero
`K ∈ 𝒦_j`, says that every nonzero combination has order at least `(κ_j - 1)/2`, that is at
least `q₀ = ⌈(κ_j - 1)/2⌉` since orders are integers. It is transcribed as: near `0`, off `0`,
the continued transform equals `s^{q₀} g(s)` with `g` analytic at `0`. This is equivalent for a
function meromorphic at `0` (as the continued transform is under (2.3)), and does not use the
convention of `meromorphicOrderAt` at non-meromorphic points. -/
structure KernelData.Hyp {m : ℕ} (A : ArithData m) (W : KernelData m) : Prop where
  pos : ∀ j, 0 < W.r j
  locBdd : ∀ j l (a b : ℝ), 0 < a → ∃ C, ∀ y ∈ Icc a b, |W.K j l y| ≤ C
  pwc : ∀ j l, PiecewiseContinuousOnPos (W.K j l)
  atZero : ∀ j l, ∃ ε : ℝ, 0 < ε ∧
    (fun y => W.K j l y - W.K0 j l) =O[𝓝[>] 0] fun y => y ^ ε
  atTop : ∀ j l (B : ℝ), 0 < B → (W.K j l) =O[atTop] fun y => y ^ (-B)
  indep : ∀ j (c : Fin (W.r j) → ℝ),
    (W.comb j c =ᵐ[MeasureTheory.volume.restrict (Ioi 0)] 0) → c = 0
  threshold : ∀ j (c : Fin (W.r j) → ℝ), c ≠ 0 → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    W.mellinCont j c =ᶠ[𝓝[≠] 0] fun s => s ^ ⌈(A.κ j - 1) / 2⌉ * g s

/-- `U_{j,K,χ}(x) = ∑_{n ≥ 1} λ_j(n) χ(n) n^{-1/2} K(nx)` (2.5). -/
def kernelSum {m : ℕ} (A : ArithData m) (W : KernelData m) (j : Fin m) (l : Fin (W.r j))
    (χ : ℕ → ℤ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, A.lam j (n + 1) * (χ (n + 1) : ℂ) / Real.sqrt (n + 1 : ℝ) *
    (W.K j l ((n + 1 : ℝ) * x) : ℂ)

/-- Real directions: a complex coefficient for each basis kernel, real at a real index.
At a complex index `Re(u U) = Re u · Re U - Im u · Im U` gives all real combinations of the real
and imaginary parts. -/
def directions {m : ℕ} (A : ArithData m) (W : KernelData m) :
    Set ((j : Fin m) → Fin (W.r j) → ℂ) :=
  {u | ∀ j, A.isReal j → ∀ l, (u j l).im = 0}

/-- `u · U_χ(x)`. -/
def dirComb {m : ℕ} (A : ArithData m) (W : KernelData m) (u : (j : Fin m) → Fin (W.r j) → ℂ)
    (χ : ℕ → ℤ) (x : ℝ) : ℝ :=
  ∑ j, ∑ l, (u j l * kernelSum A W j l χ x).re

/-- **Theorem 2.1 (sign transfer).** Under (2.1)–(2.3) and (2.6), for either sample:
(2.7) for every admissible `T` and `0 < c < d`, `inf_{u ≠ 0} Sc_{I_T}(u · U_χ) → +∞` in
probability; (2.8) if `T₋ → ∞`, `T₊ ≤ L/(log L)²` and `T₊/T₋ → ∞`, then
`inf_{u ≠ 0} Sc_{(e^{-T₊}, e^{-T₋})}(u · U_χ) / log(T₊/T₋) → +∞` in probability. -/
def Theorem_2_1 : Prop :=
  ∀ (m : ℕ) (A : ArithData m) (W : KernelData m), A.Hyp → W.Hyp A → ∀ s : Sample,
    (∀ (T : ℝ → ℝ), Admissible T → ∀ c d : ℝ, 0 < c → c < d →
      TendstoInProbTop s.points fun X D =>
        ⨅ (u) (_ : u ∈ directions A W ∧ u ≠ 0),
          signChanges (dirComb A W u (s.char D)) (windowI c d (T X))) ∧
    (∀ (Tm Tp : ℝ → ℝ), Tendsto Tm atTop atTop →
      (∀ᶠ X in atTop, Tp X ≤ log X / log (log X) ^ 2) →
      Tendsto (fun X => Tp X / Tm X) atTop atTop →
      TendstoInProbTopDiv s.points
        (fun X D => ⨅ (u) (_ : u ∈ directions A W ∧ u ≠ 0),
          signChanges (dirComb A W u (s.char D)) (Ioo (exp (-Tp X)) (exp (-Tm X))))
        (fun X _ => log (Tp X / Tm X)))

end

end LocalSigns
