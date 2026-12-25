import LocalSigns.Interfaces4b

/-!
# Transfer from local tests to sign changes

These interfaces link the auxiliary measures, the coordinates of the limit
and the finite collections of tests used in Section 7.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

/-! ## Block R, `Coords.lean` -/

/-- **Round 5a, `Coords.lean`.** The Dirichlet inverse `ρ_j` of `λ_j` exists, and is real at a
real index (`λ_j(1) = 1`). -/
def DirichletInverseExists : Prop :=
  ∀ (m : ℕ) (A : ArithData m), A.Hyp → ∀ j : Fin m, ∃ ρ : ℕ → ℂ,
    IsDirichletInverse (A.lam j) ρ ∧ (A.isReal j → ∀ n : ℕ, (ρ n).im = 0)

/-- **Round 5a, `Coords.lean`.** The threshold (2.6) for the orders of an adapted basis: if the
continued Mellin transform of a nonzero combination `b` is `s^q g(s)` near `0` with `g(0) = 1`,
then `q - κ_j/2 ≥ -1/2`. This follows from `KernelData.Hyp.threshold`, which gives
`q ≥ ⌈(κ_j - 1)/2⌉`. -/
def ThresholdOrder : Prop :=
  ∀ (m : ℕ) (A : ArithData m) (W : KernelData m), W.Hyp A →
  ∀ (j : Fin m) (b : Fin (W.r j) → ℝ) (q : ℤ), b ≠ 0 →
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 1 ∧
      W.mellinCont j b =ᶠ[𝓝[≠] 0] fun s : ℂ => s ^ q * g s) →
    -(1 / 2 : ℝ) ≤ (q : ℝ) - A.κ j / 2

/-- **Round 5a, `Coords.lean`.** The directions of Theorem 2.1 in the coordinates of
Proposition 5.3 (§7).

Take an invertible change of basis `b j` (the adapted basis (2.9)), any integers `q`, `T > 0`,
and a sample `D` with every `B_{λ_j}(1/T) ≠ 0`. Then each direction `u` gives a coefficient
vector `c`, real at real indices and nonzero iff `u` is, with
`u · U_{χ_D}(e^{-vT}) = ∑_{j,l} Re(c_{jl} Z_{j,l,D}(v))` for all `v`, where
`Z_{j,l,D} = localZ A W j (b j l) (q j l) ρ_j Y T D`. Namely
`c_{jl} = B_{λ_j}(1/T)^{-1} T^{-1-q_{jl}} ∑_{l'} u_{jl'} (b_j^{-1})_{l'l}`.

The series of `kernelSum` and `combSum` converge at `x > 0`:
- `λ_j(n)` is bounded by a divisor function, from (2.1) and `|b_j(p, ℓ)| ≤ H`;
- the kernels decay faster than any power. -/
def CoordRelation : Prop :=
  ∀ (m : ℕ) (A : ArithData m) (W : KernelData m), A.Hyp → W.AnalyticHyp →
  ∀ (b : (j : Fin m) → Fin (W.r j) → Fin (W.r j) → ℝ) (q : (j : Fin m) → Fin (W.r j) → ℤ)
    (ρ : Fin m → ℕ → ℂ), (∀ j : Fin m, LinearIndependent ℝ (b j)) →
    (∀ j : Fin m, A.isReal j → ∀ n : ℕ, (ρ j n).im = 0) →
  ∀ (Y : ℕ) (T : ℝ) (D : ℤ), 0 < T → (∀ j : Fin m, dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ) ≠ 0) →
  ∀ u : (j : Fin m) → Fin (W.r j) → ℂ, u ∈ directions A W →
    ∃ c : (j : Fin m) → Fin (W.r j) → ℂ, c ∈ coeffSpace A.isReal W.r ∧ (c = 0 ↔ u = 0) ∧
      ∀ v : ℝ, dirComb A W u (fun n : ℕ => kronecker D n) (Real.exp (-(v * T))) =
        ∑ j : Fin m, ∑ l : Fin (W.r j), (c j l * localZ A W j (b j l) (q j l) (ρ j) Y T D v).re

/-- **Round 5a, `Coords.lean`.** The coordinates are locally integrable: `v ↦ Z(v) φ(v)` is
integrable for a test `φ`.
- On a compact set of `v`, the argument `x = e^{-vT}` stays in a compact subset of `(0, ∞)`,
  where the series is uniformly bounded.
- The kernels are continuous off a countable set (`PiecewiseContinuousOnPos`). -/
def LocalZIntegrable : Prop :=
  ∀ (m : ℕ) (A : ArithData m) (W : KernelData m), A.Hyp → W.AnalyticHyp →
  ∀ (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (ρ : ℕ → ℂ) (Y : ℕ) (T : ℝ) (D : ℤ), 0 < T →
  ∀ φ : ℝ → ℝ, IsTest φ →
    Integrable (fun v : ℝ => localZ A W j c q ρ Y T D v * (φ v : ℂ))

/-- **Round 5a, `Coords.lean`.** Strictly alternating pairings with nonnegative tests on ordered
sets inside `(c, d)` give `B` sign changes of `f` on `(c, d)`
(`natCast_le_signChanges_of_integrals`). The same count holds for any `g` with
`g(x) = f(-log x / T)` on the window `I = (e^{-dT}, e^{-cT})`
(`signChanges_comp_of_strictAntiOn`). -/
def SignsToChanges : Prop :=
  ∀ (f g : ℝ → ℝ) (T c d : ℝ) (B : ℕ), 0 < T → c < d →
    (∀ x ∈ windowI c d T, g x = f (-(Real.log x) / T)) →
  ∀ (K : Fin (B + 1) → Set ℝ) (φ : Fin (B + 1) → ℝ → ℝ),
    (∀ i : Fin (B + 1), K i ⊆ Ioo c d) →
    (∀ i k : Fin (B + 1), i < k → ∀ x ∈ K i, ∀ y ∈ K k, x < y) →
    (∀ (i : Fin (B + 1)) (x : ℝ), 0 ≤ φ i x) → (∀ (i : Fin (B + 1)) (x : ℝ), φ i x ≠ 0 → x ∈ K i) →
    (∀ i : Fin (B + 1), 0 < (-1) ^ (i : ℕ) * ∫ v : ℝ, f v * φ i v) →
    (B : ℕ∞) ≤ signChanges g (windowI c d T)

/-! ## Block P, `LimitSigns.lean` -/

/-- **Round 5a, `LimitSigns.lean`.** A fixed countable family of tests.

There are nonnegative tests `φs α β i`, supported in `(α, β)` for rational `α, β`, with the
following property. Suppose every nonzero direction `c` has, in each of finitely many intervals,
a nonnegative test with a prescribed strict sign of `⟨Y_c, φ⟩`. Then finitely many of the fixed
tests already work, simultaneously for all unit directions. The unit sphere of `coeffSpace` is
compact, and `c ↦ ⟨Y_c, φ⟩` is linear.

A possible family is `∫ h(t) ψ_{2^{-n}}(· - t) dt`, where:
- `h` is a nonnegative rational step function whose support is at distance more than `2^{-n}`
  from the ends;
- `ψ` is a fixed mollifier.

The error of such a test is controlled by `MollifierPairing`, `PairingIntegralSwap` and an `L¹`
approximation of `φ` by step functions. -/
def FixedTestsCover : Prop :=
  ∃ φs : ℚ → ℚ → ℕ → ℝ → ℝ,
    (∀ (α β : ℚ) (i : ℕ), IsTest (φs α β i) ∧ (∀ v : ℝ, 0 ≤ φs α β i v) ∧
      tsupport (φs α β i) ⊆ Ioo (α : ℝ) β) ∧
    ∀ (m : ℕ) (isReal : Fin m → Prop) (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
      (F : Fin m → ℂ → ℂ),
      (∀ (j : Fin m) (l : Fin (r j)), LaplaceAdmissible (fun z : ℂ => z ^ (θ j l : ℂ) * F j z)) →
    ∀ (B : ℕ) (α β : Fin (B + 1) → ℚ), (∀ h : Fin (B + 1), α h < β h) →
      (∀ c ∈ coeffSpace isReal r, c ≠ 0 → ∀ h : Fin (B + 1), ∃ φ : ℝ → ℝ, IsTest φ ∧
        (∀ v : ℝ, 0 ≤ φ v) ∧ tsupport φ ⊆ Ioo (α h : ℝ) (β h) ∧
        0 < (-1) ^ (h : ℕ) * dirPair r θ F c φ) →
      ∃ n : ℕ, ∀ c ∈ coeffSpace isReal r, ‖c‖ = 1 → ∀ h : Fin (B + 1), ∃ i : ℕ, i < n ∧
        0 < (-1) ^ (h : ℕ) * dirPair r θ F c (φs (α h) (β h) i)

/-- **Round 5a, `LimitSigns.lean`.** Openness of the sign event, in the role of the continuous
functional `M_n` of §7.

Take finitely many functions `f h i`, jointly continuous in (direction, array of pairings), and
a compact set `S` of directions. Then the set of arrays `a` such that every direction in `S` has,
for each `h`, some `i` with `f h i c a > 0`, is open. -/
def OpenSignEvent : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (F : Type) [TopologicalSpace F] (H I : Type) [Finite H]
    [Finite I] (f : H → I → E → F → ℝ),
    (∀ (h : H) (i : I), Continuous (fun p : E × F => f h i p.1 p.2)) →
  ∀ S : Set E, IsCompact S → IsOpen {a : F | ∀ c ∈ S, ∀ h : H, ∃ i : I, 0 < f h i c a}

/-! ## Block T, `Transfer.lean` -/

/-- **Round 5a, `Transfer.lean`.** From the auxiliary weights to the original samples, at the
end of the proof of (2.7).

Suppose an event of the character depends only on `χ(n)` for `n ≥ 1`, and its weight tends to
zero under every family of weights satisfying (4.1). Then its proportion in the original sample
tends to zero. The proof uses `Lemma_4_1`, and `Kronecker_primeDisc` for the prime sample. -/
def SampleTransfer : Prop :=
  ∀ (s : Sample) (Bad : ℝ → (ℕ → ℤ) → Prop),
    (∀ (X : ℝ) (χ χ' : ℕ → ℤ), (∀ n : ℕ, 1 ≤ n → χ n = χ' n) → (Bad X χ ↔ Bad X χ')) →
    (∀ (C₀ : ℝ) (w : ℝ → ℤ → ℝ), (∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) →
      Tendsto (fun X : ℝ => ∑ D ∈ (auxRange X).filter
        (fun D : ℤ => Bad X (fun n : ℕ => kronecker D n)), w X D) atTop (𝓝 0)) →
    Tendsto (fun X : ℝ => proportion (s.points X) (fun P : ℤ => Bad X (s.char P))) atTop (𝓝 0)

/-- **Round 5a, `Transfer.lean`.** (2.8) from (2.7), at the end of §7.

Let `g` be a count that is monotone, and superadditive on ordered sets, as an infimum over
directions of sign-change counts is. Suppose that for every admissible `T`, `g` on the windows
`I_T` with `c = 1`, `d = 2` tends to infinity in probability. Then on `(e^{-T₊}, e^{-T₋})` it is
eventually larger than any multiple of `log(T₊/T₋)`.

Route: for `J = ⌊log(T₊/T₋)/log 2⌋`, the blocks `h < J` are the windows of `2^h T₋`.
- Apply the hypothesis with `T = 2^{h*} T₋` for the worst block `h*(X)`; this `T` is admissible.
  So the probability of a bad block tends to zero uniformly in `h`.
- Hence the expected fraction of bad blocks tends to zero (Markov).
- Add the counts on the good blocks. -/
def BlocksFromWindows : Prop :=
  ∀ (S : ℝ → Finset ℤ) (g : ℝ → ℤ → Set ℝ → ℕ∞),
    (∀ (X : ℝ) (D : ℤ) (I J : Set ℝ), I ⊆ J → g X D I ≤ g X D J) →
    (∀ (X : ℝ) (D : ℤ) (I J : Set ℝ), (∀ x ∈ I, ∀ y ∈ J, x < y) →
      g X D I + g X D J ≤ g X D (I ∪ J)) →
    (∀ T : ℝ → ℝ, Admissible T →
      TendstoInProbTop S (fun (X : ℝ) (D : ℤ) => g X D (windowI 1 2 (T X)))) →
    ∀ Tm Tp : ℝ → ℝ, Tendsto Tm atTop atTop →
      (∀ᶠ X in atTop, Tp X ≤ Real.log X / Real.log (Real.log X) ^ 2) →
      Tendsto (fun X : ℝ => Tp X / Tm X) atTop atTop →
      TendstoInProbTopDiv S
        (fun (X : ℝ) (D : ℤ) => g X D (Ioo (Real.exp (-Tp X)) (Real.exp (-Tm X))))
        (fun (X : ℝ) (_ : ℤ) => Real.log (Tp X / Tm X))

/-! ## Block K, `Fekete.lean` -/

/-- **Round 5a, `Fekete.lean`.** The identity (1.2): for a sequence of period `q` with
`χ(q) = 0`, `A_χ(y) = F_χ(e^{-1/y}) / (1 - e^{-q/y})` for `y > 0`. -/
def FeketeIdentity : Prop :=
  ∀ (χ : ℕ → ℤ) (q : ℕ), 0 < q → (∀ n : ℕ, χ (n + q) = χ n) → χ q = 0 → ∀ y : ℝ, 0 < y →
    smoothSum χ y = (fekete χ q).eval (Real.exp (-(1 / y))) / (1 - Real.exp (-((q : ℝ) / y)))

/-- **Round 5a, `Fekete.lean`.** For large `X`, the characters of both samples are periodic
modulo the conductor and vanish at it:
- `(n/P)` modulo `P`;
- the Kronecker symbol `(D/n)` of a fundamental discriminant, modulo `|D|`.

For `D ≡ 1 mod 4`, `(D/n) = (n/|D|)` by reciprocity (compare `kronecker_primeDisc`). For
`D = 4m`, `(D/n)` vanishes at even `n` and equals `(m/n)` at odd `n`. -/
def CharPeriodic : Prop :=
  ∀ s : Sample, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ D ∈ s.points X,
    (∀ n : ℕ, s.char D (n + s.conductor D) = s.char D n) ∧ s.char D (s.conductor D) = 0

/-- **Round 5a, `Fekete.lean`.** For Corollary 1.3 (iii): `B` sign changes of a real polynomial
on an order-connected set give `B` distinct sign-changing zeros there, that is zeros of odd
multiplicity. Between two points of opposite sign there is a zero of odd multiplicity. -/
def OddRootsFromChanges : Prop :=
  ∀ (F : Polynomial ℝ) (I : Set ℝ) (B : ℕ), I.OrdConnected →
    (B : ℕ∞) ≤ signChanges (fun t : ℝ => F.eval t) I → B ≤ signChangingZeros F I

/-! ## Block A, `AuxSigns.lean` -/

/-- **Round 5a, `AuxSigns.lean`** (proved using `Proposition_6_1` and the targets of
blocks R and P). **(2.7) under the auxiliary weights**, which is the proof of §7 before the
transfer to the original samples. For weights satisfying (4.1), the weight of
`{inf_{u ≠ 0} Sc_{I_T}(u · U_{χ_D}) ≤ B}` tends to zero.

Route (§7):
- **Coordinates.**
  - `adaptedBasis` gives `b` and `q`, and `ThresholdOrder` gives the threshold of
    `Proposition_6_1`.
  - `DirichletInverseExists` gives `ρ_j`.
  - Fix `ε > 0` and `B + 2` ordered rational intervals in `(c, d)`.
- **The limit side.**
  - `LimitObjectExists` gives the limit objects.
  - `Proposition_6_1` with `FixedTestsCover`: a.s., for some `n`, every unit direction has the
    sign `(-1)^h` on a fixed test `i < n` of block `h`. Admissibility of `z^θ e^{G_j}` is from
    `lemma52`.
  - Pick `n` for which this event has probability `> 1 - ε`. The event is the preimage of an
    open set of the pairing array (`OpenSignEvent`, with `S` the unit sphere of `coeffSpace`).
- **Transfer.**
  - `Proposition_5_3` on the coordinates `(j, l, h, i < n)`, by the Portmanteau theorem, gives the open-set inequality.
  - `AuxProbBridge` converts the `auxProb` measures into sums of weights.
  - `Proposition_5_1` (first conjunct) makes every `B_{λ_j}(1/T) ≠ 0` with probability tending
    to one.
- **Sign changes.** On the intersection, for each `u ≠ 0`:
  - `CoordRelation` gives a coefficient vector `c ≠ 0`, which we normalize.
  - With `f(v) = ∑ Re(c Z(v))`, `LocalZIntegrable` gives `∫ f φ = ∑ Re(c ∫ Z φ)`.
  - `SignsToChanges` gives `B + 1` sign changes. -/
def AuxSignChanges : Prop :=
  ∀ (m : ℕ) (A : ArithData m) (W : KernelData m), A.Hyp → W.Hyp A →
  ∀ (C₀ : ℝ) (T : ℝ → ℝ) (w : ℝ → ℤ → ℝ), Admissible T →
    (∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) → ∀ c d : ℝ, 0 < c → c < d → ∀ B : ℕ,
    Tendsto (fun X : ℝ => ∑ D ∈ (auxRange X).filter (fun D : ℤ =>
        ⨅ (u) (_ : u ∈ directions A W ∧ u ≠ 0),
          signChanges (dirComb A W u (fun n : ℕ => kronecker D n)) (windowI c d (T X)) ≤ B),
      w X D) atTop (𝓝 0)

end

end LocalSigns
