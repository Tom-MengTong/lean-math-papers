import LocalSigns.Interfaces5c

/-!
# The Hecke relation and the third prime sum

In this intermediate interface, the nebentypus is tied to the coefficients by
the Hecke relation at primes away from the level. The identity for the second
prime power and the Dirichlet prime sum give κ and the third relation of (2.2).
`Interfaces5e.lean` reduces the remaining local conditions to the Euler factors.
-/

namespace LocalSigns

open Real Set Filter Topology Classical
open scoped ENNReal MatrixGroups

noncomputable section

/-- The fields of `ArithData.Hyp` other than `orth₃`, copied from `Statements.lean` with explicit
binder types added. -/
structure ArithData.HypLit {m : ℕ} (A : ArithData m) : Prop where
  one : ∀ j : Fin m, A.lam j 1 = 1
  mult : ∀ (j : Fin m) (a n : ℕ), Nat.Coprime a n → A.lam j (a * n) = A.lam j a * A.lam j n
  real : ∀ j : Fin m, A.isReal j → ∀ n : ℕ, (A.lam j n).im = 0
  bound : ∀ (j : Fin m) (p ℓ : ℕ), p.Prime → 1 ≤ ℓ → ‖A.b j p ℓ‖ ≤ A.H
  log_factor : ∀ (j : Fin m) (p ℓ : ℕ), p.Prime → 1 ≤ ℓ →
    (ℓ : ℂ) * A.lam j (p ^ ℓ) = ∑ s ∈ Finset.Icc 1 ℓ, A.b j p s * A.lam j (p ^ (ℓ - s))
  orth₁ : ∀ i j : Fin m, HolEquivAtZero
    (fun w : ℂ => ∑' p : Nat.Primes, A.b i p 1 * (starRingEnd ℂ) (A.b j p 1) / (p : ℂ) ^ (1 + w))
    (fun w : ℂ => if i = j then Complex.log (1 / w) else 0)
  orth₂ : ∀ i j : Fin m, HolEquivAtZero
    (fun w : ℂ => ∑' p : Nat.Primes, A.b i p 1 * A.b j p 1 / (p : ℂ) ^ (1 + w))
    (fun w : ℂ => if i = j ∧ A.isReal j then Complex.log (1 / w) else 0)

/-- **The hypothesis of Theorem 1.1, without the κ computation** (see the module docstring). -/
def NewformInputsHecke (N : ℕ) (k : ℤ) : Prop :=
  ∃ (m : ℕ) (A : ArithData m) (r : Fin m → ℕ) (h : (j : Fin m) → Fin (r j) → ℕ)
    (ω : Fin m → DirichletCharacter ℂ N),
    -- 1. Lemma 3.1 without its κ computation
    A.HypLit ∧
    -- 2. the Hecke relation, tying `ω_j` (the nebentypus lifted to modulus `N`) to `λ_j`
    (∀ (j : Fin m) (p : ℕ), p.Prime → ¬ p ∣ N →
      A.lam j p ^ 2 - A.lam j (p ^ 2) = ω j (p : ZMod N)) ∧
    -- 3. Atkin–Lehner–Li: the `f_j(hz)`, `f̄_j(hz)` span `S_k(Γ₁(N))`
    (∀ j : Fin m, 0 < r j) ∧ (∀ (j : Fin m) (l : Fin (r j)), 0 < h j l) ∧
    (∀ j : Fin m, Function.Injective (h j)) ∧
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) k,
      ∃ c c' : (j : Fin m) → Fin (r j) → ℂ, ∀ n : ℕ, 1 ≤ n → fourierCoeff f n =
        ∑ j : Fin m, ∑ l : Fin (r j), if h j l ∣ n then
          (c j l * A.lam j (n / h j l) + c' j l * (starRingEnd ℂ) (A.lam j (n / h j l))) *
            ((((n / h j l : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
        else 0

/-- `NewformInputsHecke` for every even weight `k ≥ 2` and level `N ≥ 1`. -/
def NewformInputsHeckeAll : Prop :=
  ∀ (k : ℤ), Even k → 2 ≤ k → ∀ N : ℕ, 0 < N → NewformInputsHecke N k

/-- **Round 5d, `DirichletPrimes.lean`.** For a Dirichlet character `χ` mod `N ≥ 1`,
`∑_p χ(p) p^{-1-w} ≃ 1_{χ principal} log(1/w)`, for every `χ`, imprimitive ones included. The
values `χ(p) = 0` at `p ∣ N` are the genuine values, not junk. It is false at `N = 0`, hence
`0 < N`. For principal `χ` it is `primeSum_holEquiv` (`ZetaOrth.lean`) minus the finitely many
`p ∣ N`. Otherwise it is `log L(1+w, χ)` up to a function holomorphic at `0`; this uses that
`L(s, χ)` is holomorphic and nonzero at `1`, and a choice of branch of the logarithm. -/
def DirichletPrimeSum : Prop :=
  ∀ N : ℕ, 0 < N → ∀ χ : DirichletCharacter ℂ N, HolEquivAtZero
    (fun w : ℂ => ∑' p : Nat.Primes, χ (p : ZMod N) / (p : ℂ) ^ (1 + w))
    (fun w : ℂ => if χ = 1 then Complex.log (1 / w) else 0)

/-- **Round 5d, `HeckeLit.lean`.** The κ computation of Lemma 3.1: `NewformInputsHecke` gives
`NewformInputsLit`, with `κ_j` set by the formula and `orth₃` derived. -/
def HeckeToLit : Prop :=
  DirichletPrimeSum → ∀ (N : ℕ) (k : ℤ), 0 < N → NewformInputsHecke N k → NewformInputsLit N k

end

end LocalSigns
