import LocalSigns.Main

/-!
# Real coordinates for the oldform expansion

This intermediate interface retains both prime-sum hypotheses and the formula for κ.
`Interfaces5d.lean` replaces the latter by a Hecke relation.
See `Interfaces5e.lean` for the final hypothesis of Theorem 1.1.
-/

namespace LocalSigns

open Real Set Filter Topology Classical
open scoped ENNReal MatrixGroups

noncomputable section

/-- **The literature form of the hypothesis of Theorem 1.1** (see the module docstring). -/
def NewformInputsLit (N : ℕ) (k : ℤ) : Prop :=
  ∃ (m : ℕ) (A : ArithData m) (r : Fin m → ℕ) (h : (j : Fin m) → Fin (r j) → ℕ)
    (ω : Fin m → DirichletCharacter ℂ N),
    -- 1. Lemma 3.1
    A.Hyp ∧
    (∀ j : Fin m, A.κ j = (if A.isReal j then 1 else 0) - 2 * (if ω j = 1 then 1 else 0)) ∧
    -- 2. Atkin–Lehner–Li: the `f_j(hz)`, `f̄_j(hz)` span `S_k(Γ₁(N))`
    (∀ j : Fin m, 0 < r j) ∧ (∀ (j : Fin m) (l : Fin (r j)), 0 < h j l) ∧
    (∀ j : Fin m, Function.Injective (h j)) ∧
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) k,
      ∃ c c' : (j : Fin m) → Fin (r j) → ℂ, ∀ n : ℕ, 1 ≤ n → fourierCoeff f n =
        ∑ j : Fin m, ∑ l : Fin (r j), if h j l ∣ n then
          (c j l * A.lam j (n / h j l) + c' j l * (starRingEnd ℂ) (A.lam j (n / h j l))) *
            ((((n / h j l : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
        else 0

/-- `NewformInputsLit` for every even weight `k ≥ 2` and level `N ≥ 1`. -/
def NewformInputsLitAll : Prop :=
  ∀ (k : ℤ), Even k → 2 ≤ k → ∀ N : ℕ, 0 < N → NewformInputsLit N k

/-- **Round 5c, `NewformLit.lean`.** The two elementary steps: the literature form gives
`NewformInputs`. -/
def NewformLitToInputs : Prop :=
  ∀ (N : ℕ) (k : ℤ), NewformInputsLit N k → NewformInputs N k

end

end LocalSigns
