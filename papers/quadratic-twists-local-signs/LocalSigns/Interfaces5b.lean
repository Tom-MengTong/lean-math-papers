import LocalSigns.Interfaces5a
import LocalSigns.SanityKernels

/-!
# Interfaces for round 5b of stage 5: the main theorems

Stage 5 of the formalization of the paper, round 5b. Each block
takes `Theorem_2_1` (assembled from round 5a) as a hypothesis, so that they can run in parallel
with round 5a:

* `Theorem21.lean` (block M1): `Theorem_2_1` from `AuxSignChanges`, `SampleTransfer` and
  `BlocksFromWindows`;
* `Theorem12.lean` (block M2): `SharpSmoothCoords`, `Theorem_1_2`;
* `Corollary13.lean` (block M3): `Corollary_1_3_charSums`, `Corollary_1_3_fekete` and
  `Corollary_1_3_sharpIntegers`, assuming `Theorem_2_1`, `SharpSmoothCoords` and the block K
  targets of round 5a;
* `Theorem11.lean` (block M4): `LamPolyBound`, and `Theorem_1_1` and `Corollary_1_3_cusp` under
  the explicit hypothesis `NewformInputsAll`.

**The explicit hypothesis of Theorem 1.1.** mathlib has no Hecke theory. `NewformInputs N k` says:
- there are arithmetic data `λ_j` with `(2.1)–(2.2)` (`ArithData.Hyp`) and `κ_j ≤ 1`, which is
  Lemma 3.1 (Deligne, Rankin–Selberg, Soundararajan–Thorner, strong multiplicity one);
- every real cusp form of weight `k` on `Γ₁(N)` has coefficients
  `a_f(n) = ∑_{j,h} [h ∣ n] Re(c_{j,h} λ_j(n/h)) (n/h)^{(k-1)/2}`, with `c` real at real indices
  (Atkin–Lehner–Li, with conjugate pairs combined).

The substitution (3.1), the change of coordinates, `χ_P(h) ≠ 0` for large `P`, and
`f ≠ 0 ⇒ c ≠ 0` (by `qExpansion_injective`) are proved, not assumed. So `Theorem_1_1` is proved
**under** `NewformInputsAll`; this is not an unconditional formalization of Theorem 1.1.

For the final cusp-form hypothesis see `NewformInputsLocalAll` in
`Interfaces5e.lean` and its application in `LocalHecke.lean`.
-/

namespace LocalSigns

open Real Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

/-! ## Block M2, `Theorem12.lean` -/

/-- **Round 5b, `Theorem12.lean`.** The coordinates of §3.3: for the data `λ = 1`,
`K₁ = √t 1_{(0,1]}` and `K₂ = √t e^{-t}`, `u · U_χ(x) = √x (Re u₁ S_χ(1/x) + Re u₂ A_χ(1/x))` for
`x > 0`. Both sides use `tsum`; for `K₂` the two series are summable together, and the identity
holds in either case. -/
def SharpSmoothCoords : Prop :=
  ∀ (χ : ℕ → ℤ) (u : (j : Fin 1) → Fin (SharpSmooth.W1.r j) → ℂ) (x : ℝ), 0 < x →
    dirComb SharpSmooth.A1 SharpSmooth.W1 u χ x =
      Real.sqrt x * ((u 0 ⟨0, by decide⟩).re * sharpSum χ (1 / x) +
        (u 0 ⟨1, by decide⟩).re * smoothSum χ (1 / x))

/-! ## Block M3, `Corollary13.lean` -/

/-- Part (ii) of `Corollary_1_3` (character sums), verbatim. -/
def Corollary_1_3_charSums : Prop :=
  ∀ α β : ℝ, 0 < α → α < β → β < 1 →
    ∀ s : Sample,
      TendstoInProbTopDiv s.points
        (fun _ D => ⨅ (uv : ℝ × ℝ) (_ : uv ≠ 0),
          signChanges (fun y => uv.1 * sharpSum (s.char D) y + uv.2 * smoothSum (s.char D) y)
            {y | log (s.conductor D : ℝ) ^ α < log y ∧ log y < log (s.conductor D : ℝ) ^ β ∧
              0 < y})
        (fun _ D => log (log (s.conductor D : ℝ)))

/-- Part (iii) of `Corollary_1_3` (zeros of Fekete polynomials), verbatim. -/
def Corollary_1_3_fekete : Prop :=
  ∀ α β : ℝ, 0 < α → α < β → β < 1 →
    ∀ s : Sample,
      TendstoInProbTopDiv s.points
        (fun _ D => (signChangingZeros (fekete (s.char D) (s.conductor D))
          {t | exp (-(log (s.conductor D : ℝ) ^ β)) < 1 - t ∧
            1 - t < exp (-(log (s.conductor D : ℝ) ^ α))} : ℕ∞))
        (fun _ D => log (log (s.conductor D : ℝ)))

/-! ## Block M4, `Theorem11.lean` -/

/-- Part (i) of `Corollary_1_3` (cusp forms), verbatim. -/
def Corollary_1_3_cusp : Prop :=
  ∀ α β : ℝ, 0 < α → α < β → β < 1 →
    ∀ (k : ℤ), Even k → 2 ≤ k → ∀ N : ℕ, 0 < N → (∃ f ∈ realCuspForms N k, f ≠ 0) →
      ∀ (M a : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M),
        TendstoInProbTopDiv (Sample.prime M a hM ha).points
          (fun _ P => ⨅ (f) (_ : f ∈ realCuspForms N k ∧ f ≠ 0),
            signChanges (twistOnAxis (fun n => (fourierCoeff f n).re)
              ((Sample.prime M a hM ha).char P))
              {x | log (P : ℝ) ^ α < -log x ∧ -log x < log (P : ℝ) ^ β ∧ 0 < x})
          (fun _ P => log (log (P : ℝ)))

/-- **Round 5b, `Theorem11.lean`.** The coefficients of arithmetic data satisfying (2.1)–(2.2)
grow at most polynomially (`|λ(p^ℓ)| ≤ binom(H+ℓ-1, ℓ)` by induction on `ℓ`, then
multiplicativity). -/
def LamPolyBound : Prop :=
  ∀ (m : ℕ) (A : ArithData m), A.Hyp → ∀ j : Fin m, ∃ C K : ℝ, ∀ n : ℕ, 1 ≤ n →
    ‖A.lam j n‖ ≤ C * (n : ℝ) ^ K

/-- The kernels `K_h(y) = (hy)^{m₀} e^{-hy}` of §3.1, `m₀ = k/2`, `K₀ = 0`. -/
def newformKernels {m : ℕ} (k : ℤ) (r : Fin m → ℕ) (h : (j : Fin m) → Fin (r j) → ℕ) :
    KernelData m where
  r := r
  K := fun (j : Fin m) (l : Fin (r j)) (y : ℝ) =>
    ((h j l : ℝ) * y) ^ (k / 2).toNat * Real.exp (-((h j l : ℝ) * y))
  K0 := fun (_ : Fin m) (_ : Fin (r _)) => 0

/-- **The explicit hypothesis of Theorem 1.1** (Lemma 3.1 and the Atkin–Lehner–Li
decomposition; see the module docstring). -/
def NewformInputs (N : ℕ) (k : ℤ) : Prop :=
  ∃ (m : ℕ) (A : ArithData m) (r : Fin m → ℕ) (h : (j : Fin m) → Fin (r j) → ℕ),
    A.Hyp ∧ (∀ j : Fin m, A.κ j ≤ 1) ∧ (∀ j : Fin m, 0 < r j) ∧
    (∀ (j : Fin m) (l : Fin (r j)), 0 < h j l) ∧ (∀ j : Fin m, Function.Injective (h j)) ∧
    ∀ f ∈ realCuspForms N k, ∃ c : (j : Fin m) → Fin (r j) → ℂ,
      (∀ j : Fin m, A.isReal j → ∀ l : Fin (r j), (c j l).im = 0) ∧
      ∀ n : ℕ, 1 ≤ n → (fourierCoeff f n).re =
        ∑ j : Fin m, ∑ l : Fin (r j), if h j l ∣ n then
          (c j l * A.lam j (n / h j l)).re * ((n / h j l : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2)
        else 0

/-- `NewformInputs` for every even weight `k ≥ 2` and level `N ≥ 1`. -/
def NewformInputsAll : Prop :=
  ∀ (k : ℤ), Even k → 2 ≤ k → ∀ N : ℕ, 0 < N → NewformInputs N k

end

end LocalSigns
