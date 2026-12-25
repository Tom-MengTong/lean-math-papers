import LocalSigns.Interfaces5d

/-!
# Round 5e: the (2.1) step of Lemma 3.1 stripped from the hypothesis of Theorem 1.1

`NewformInputsHecke` (`Interfaces5d.lean`) still assumes (2.1) in coefficient form (`bound`,
`log_factor`). The first paragraph of the proof of Lemma 3.1 derives (2.1) from the local
factors: `b_j(p,ℓ) = α_p^ℓ + β_p^ℓ`, hence `|b| ≤ 2`.
`NewformInputsLocal` assumes the local factors themselves. It mentions no `b_j(p,ℓ)` and no `H`:
those are the manuscript's derived quantities, and the proof of `LocalToHecke` constructs them
(`b_j(p,ℓ) = α_p^ℓ + β_p^ℓ`, `H = 2`). That proof also derives `λ_j(1) = 1`, the coefficient form
of (2.1) (Newton's identity in two variables) and the Hecke relation. See `LocalHecke.lean` for the proof.

**The data, as intended**:
- `λ_j(n) = a_{f_j}(n) n^{-(k-1)/2}`, for one representative `f_j` of each pair of newforms of
  levels `N_j ∣ N` that are conjugate under coefficientwise conjugation;
- `isReal j` exactly when all coefficients of `f_j` are real;
- `h j l` runs over the divisors of `N/N_j`;
- `ω_j` is the nebentypus of `f_j`, lifted to modulus `N`.

The formal hypothesis asks for data satisfying the following conditions. Section 3
of the paper explains how to obtain such data from classical newforms.

`NewformInputsLocal` has five clauses:
1. **Multiplicativity** `λ_j(an) = λ_j(a) λ_j(n)` for coprime `a, n`: normalized Hecke
   eigenforms (Miyake 4.5.16; §2.1).
2. **Real indices**: `λ_j` is real at a real index. This is the convention of §3.1.
3. **Local factors.** For every prime `p` there are `α, β` with `|α|, |β| ≤ 1` such that
   `∑_ℓ λ_j(p^ℓ) u^ℓ = (1 - αu)^{-1}(1 - βu)^{-1}`, written coefficientwise as
   `λ_j(p^ℓ) = ∑_{i ≤ ℓ} α^i β^{ℓ-i}`, and `αβ = ω_j(p)` when `p ∤ N`.
   - At `p ∤ N_j`, `α, β` are the Satake parameters: the Euler factor of Miyake 4.5.16 with
     `αβ = ω_j(p)`, and `|α| = |β| = 1` by the second sentence of Deligne, Théorème 8.2 (on the
     absolute values of the roots). The first sentence alone does not give this.
   - At `p ∣ N_j`, take `α = λ_j(p)`, `β = 0`. The Euler factor there is `(1 - a(p)p^{-s})^{-1}`
     (Miyake 4.5.16), so `λ_j(p^ℓ) = λ_j(p)^ℓ`. The three cases of Miyake 4.6.17 give
     `|λ_j(p)| ∈ {1, 0, p^{-1/2}}`, hence `≤ 1`.

   This is weaker than the literature in three ways: `≤ 1` replaces `= 1`; two nonzero parameters
   are allowed at bad primes; and the product condition is required only at `p ∤ N`. Since `ω_j` is the nebentypus lifted to modulus `N`, the product condition at
   `p ∤ N` gives the Hecke relation `λ_j(p)² - λ_j(p²) = ω_j(p)`, which determines `ω_j`.
4. **The first two relations of (2.2)**, written with `b_j(p) = λ_j(p)`. This is still the
   manuscript's computation (taking logarithms) from these sources:
   - Brumley: the simple pole after (6), and nonvanishing by Theorem 5 at `t = 0`;
   - Soundararajan–Thorner (2.2), (2.6);
   - Miyake 4.6.15, 4.6.19, with the contragredient corresponding to the conjugate
     coefficients.

   Stripping it would mean restating Brumley for Euler products given by local coefficients.
   mathlib has no Rankin–Selberg theory, so this is not done.
5. **Atkin–Lehner–Li, spanning only**, as in `NewformInputsLit`.

**What is still left of the manuscript's own reasoning**.
Clause 4 contains the manuscript's derivation of the first two relations of (2.2) (lines 456–476):
- taking logarithms;
- deleting the bad factors by Soundararajan–Thorner;
- treating the contragredient as conjugation;
- locating the poles by uniqueness together with the choice of representatives.

Clause 5 relies on restoring the conjugates. These steps are not stripped; no other cheap strip is
known. Every bound variable has an explicit type.
-/

namespace LocalSigns

open Real Set Filter Topology Classical
open scoped ENNReal MatrixGroups

noncomputable section

/-- `h_ℓ(α, β) = ∑_{i ≤ ℓ} α^i β^{ℓ-i}`, the coefficient of `u^ℓ` in `(1 - αu)⁻¹(1 - βu)⁻¹`. -/
def localCoeff (α β : ℂ) (ℓ : ℕ) : ℂ := ∑ i ∈ Finset.range (ℓ + 1), α ^ i * β ^ (ℓ - i)

/-- **The hypothesis of Theorem 1.1, in terms of the local factors** (see the module
docstring). -/
def NewformInputsLocal (N : ℕ) (k : ℤ) : Prop :=
  ∃ (m : ℕ) (lam : Fin m → ℕ → ℂ) (isReal : Fin m → Prop) (r : Fin m → ℕ)
    (h : (j : Fin m) → Fin (r j) → ℕ) (ω : Fin m → DirichletCharacter ℂ N),
    -- 1. multiplicativity (normalized Hecke eigenforms)
    (∀ (j : Fin m) (a n : ℕ), Nat.Coprime a n → lam j (a * n) = lam j a * lam j n) ∧
    -- 2. real indices
    (∀ j : Fin m, isReal j → ∀ n : ℕ, (lam j n).im = 0) ∧
    -- 3. local factors (Euler product, Deligne, bad-prime formulas)
    (∀ (j : Fin m) (p : ℕ), p.Prime → ∃ α β : ℂ, ‖α‖ ≤ 1 ∧ ‖β‖ ≤ 1 ∧
      (¬ p ∣ N → α * β = ω j (p : ZMod N)) ∧ ∀ ℓ : ℕ, lam j (p ^ ℓ) = localCoeff α β ℓ) ∧
    -- 4. the first two relations of (2.2), with `b_j(p) = λ_j(p)`
    (∀ i j : Fin m, HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, lam i p * (starRingEnd ℂ) (lam j p) / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => if i = j then Complex.log (1 / w) else 0)) ∧
    (∀ i j : Fin m, HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, lam i p * lam j p / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => if i = j ∧ isReal j then Complex.log (1 / w) else 0)) ∧
    -- 5. Atkin–Lehner–Li: the `f_j(hz)`, `f̄_j(hz)` span `S_k(Γ₁(N))`
    (∀ j : Fin m, 0 < r j) ∧ (∀ (j : Fin m) (l : Fin (r j)), 0 < h j l) ∧
    (∀ j : Fin m, Function.Injective (h j)) ∧
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) k,
      ∃ c c' : (j : Fin m) → Fin (r j) → ℂ, ∀ n : ℕ, 1 ≤ n → fourierCoeff f n =
        ∑ j : Fin m, ∑ l : Fin (r j), if h j l ∣ n then
          (c j l * lam j (n / h j l) + c' j l * (starRingEnd ℂ) (lam j (n / h j l))) *
            ((((n / h j l : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
        else 0

/-- `NewformInputsLocal` for every even weight `k ≥ 2` and level `N ≥ 1`. -/
def NewformInputsLocalAll : Prop :=
  ∀ (k : ℤ), Even k → 2 ≤ k → ∀ N : ℕ, 0 < N → NewformInputsLocal N k

/-- **Round 5e, `LocalHecke.lean`.** The (2.1) step of Lemma 3.1. Choose `α_p, β_p` and build
the arithmetic data with `b_j(p,ℓ) = α_p^ℓ + β_p^ℓ` (and, say, `0` at non-primes) and `H = 2`.
Then `NewformInputsLocal` gives `NewformInputsHecke`:
- `λ_j(1) = 1`, at `ℓ = 0`;
- `bound`, by the triangle inequality;
- `log_factor`, by Newton's identity;
- the Hecke relation, as `λ(p)² - λ(p²) = αβ`;
- `orth₁`, `orth₂`, since `b_j(p,1) = α + β = λ_j(p)`. -/
def LocalToHecke : Prop :=
  ∀ (N : ℕ) (k : ℤ), NewformInputsLocal N k → NewformInputsHecke N k

end

end LocalSigns
