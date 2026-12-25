import LocalSigns.Interfaces5b
set_option autoImplicit false
open LocalSigns

/-!
# A polynomial bound for the coefficients from the local recurrence
-/

namespace LocalSigns.LamPoly

theorem primePow_bound {m : ℕ} (A : ArithData m) (hA : A.Hyp) (j : Fin m) (p : ℕ)
    (hp : p.Prime) (ℓ : ℕ) : ‖A.lam j (p ^ ℓ)‖ ≤ ((A.H : ℝ) + 1) ^ ℓ := by
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    rcases ℓ with _ | ℓ
    · simp [hA.one j]
    · have key := hA.log_factor j p (ℓ + 1) hp (by omega)
      have hH : (0 : ℝ) ≤ (A.H : ℝ) := Nat.cast_nonneg _
      have hterm : ∀ s ∈ Finset.Icc 1 (ℓ + 1),
          ‖A.b j p s * A.lam j (p ^ (ℓ + 1 - s))‖ ≤ (A.H : ℝ) * ((A.H : ℝ) + 1) ^ ℓ := by
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.1 hs
        rw [norm_mul]
        refine mul_le_mul (hA.bound j p s hp hs1) ?_ (norm_nonneg _) hH
        calc ‖A.lam j (p ^ (ℓ + 1 - s))‖ ≤ ((A.H : ℝ) + 1) ^ (ℓ + 1 - s) := ih _ (by omega)
          _ ≤ ((A.H : ℝ) + 1) ^ ℓ := pow_le_pow_right₀ (by linarith) (by omega)
      have hsum : ‖((ℓ + 1 : ℕ) : ℂ) * A.lam j (p ^ (ℓ + 1))‖ ≤
          ((ℓ + 1 : ℕ) : ℝ) * ((A.H : ℝ) * ((A.H : ℝ) + 1) ^ ℓ) := by
        rw [key]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum hterm).trans ?_
        simp
      rw [norm_mul, Complex.norm_natCast] at hsum
      have hpos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
      have h1 : ‖A.lam j (p ^ (ℓ + 1))‖ ≤ (A.H : ℝ) * ((A.H : ℝ) + 1) ^ ℓ :=
        le_of_mul_le_mul_left hsum hpos
      calc ‖A.lam j (p ^ (ℓ + 1))‖ ≤ (A.H : ℝ) * ((A.H : ℝ) + 1) ^ ℓ := h1
        _ ≤ ((A.H : ℝ) + 1) * ((A.H : ℝ) + 1) ^ ℓ := by
          gcongr; linarith
        _ = ((A.H : ℝ) + 1) ^ (ℓ + 1) := by ring

theorem lamPolyBound : LamPolyBound := by
  intro m A hA j
  set K : ℝ := Real.logb 2 ((A.H : ℝ) + 1) with hK
  have hH1 : (1 : ℝ) ≤ (A.H : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) A.H; linarith
  have hK0 : 0 ≤ K := Real.logb_nonneg (by norm_num) hH1
  have h2K : (2 : ℝ) ^ K = (A.H : ℝ) + 1 := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  refine ⟨1, K, ?_⟩
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p ℓ hp hℓ =>
    intro _
    have hp' : p.Prime := hp
    calc ‖A.lam j (p ^ ℓ)‖ ≤ ((A.H : ℝ) + 1) ^ ℓ := primePow_bound A hA j p hp' ℓ
      _ = ((2 : ℝ) ^ K) ^ ℓ := by rw [h2K]
      _ ≤ ((p : ℝ) ^ K) ^ ℓ := by
          gcongr
          exact_mod_cast hp'.two_le
      _ = 1 * (((p ^ ℓ : ℕ) : ℝ)) ^ K := by
          rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
            Real.rpow_mul (by positivity), Real.rpow_natCast]
          push_cast; rfl
  | zero => intro h; omega
  | one => intro _; simp [hA.one j]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [hA.mult j a b hab, norm_mul]
    have hA' := iha (by omega)
    have hB' := ihb (by omega)
    calc ‖A.lam j a‖ * ‖A.lam j b‖ ≤ (1 * (a : ℝ) ^ K) * (1 * (b : ℝ) ^ K) :=
          mul_le_mul hA' hB' (norm_nonneg _) (by positivity)
      _ = 1 * ((a * b : ℕ) : ℝ) ^ K := by
          push_cast
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring

/-- `H = 0`: the bound forces `λ(p^ℓ) = 0` for `ℓ ≥ 1`. -/
example {m : ℕ} (A : ArithData m) (hA : A.Hyp) (hH : A.H = 0) (j : Fin m) (p ℓ : ℕ)
    (hp : p.Prime) (hℓ : 1 ≤ ℓ) : A.lam j (p ^ ℓ) = 0 := by
  have key := hA.log_factor j p ℓ hp hℓ
  have hb : ∀ s ∈ Finset.Icc 1 ℓ, A.b j p s = 0 := fun (s : ℕ) hs =>
    norm_le_zero_iff.1 (by simpa [hH] using hA.bound j p s hp (Finset.mem_Icc.1 hs).1)
  rw [Finset.sum_eq_zero (fun (s : ℕ) hs => by rw [hb s hs, zero_mul])] at key
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  exact (mul_eq_zero.1 key).resolve_left hℓ'

end LocalSigns.LamPoly

