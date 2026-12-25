import LocalSigns.NewformLit
import LocalSigns.Interfaces5d

set_option autoImplicit false

/-!
# Round 5d, `HeckeLit.lean`: the κ computation of Lemma 3.1

`HeckeToLit` (`Interfaces5d.lean`): given `DirichletPrimeSum`, the hypothesis `NewformInputsHecke`
(Lemma 3.1 without its κ computation, plus the Hecke relation) gives `NewformInputsLit`.

* `κ_j` is set by the formula `κ_j = 1_{j real} - 2·1_{ω_j principal}`; `λ_j`, `isReal`, `b`, `H`
  are kept. So the κ clause of `NewformInputsLit` holds by definition.
* `orth₃` for these `κ_j` is `HeckeLit.orth3_of_hecke`. It uses `one`, `bound`,
  `log_factor`, `orth₂ j j`, the Hecke relation and `DirichletPrimeSum` at level `N`: by the Hecke
  relation `b_j(p,2) = b_j(p)² - 2ω_j(p)` at `p ∤ N`, the finitely many `p ∣ N` contribute a
  function holomorphic everywhere, and the two remaining prime sums are `orth₂ j j` and
  `DirichletPrimeSum` for `ω_j`. This is the last two sentences of the proof of Lemma 3.1.
* The other fields of `ArithData.Hyp` do not mention `κ`, and the Atkin–Lehner–Li clause does not
  either; they transfer unchanged.

`DirichletPrimeSum` stays a hypothesis here; it is a separate target (`DirichletPrimes.lean`).
-/

namespace LocalSigns

namespace HeckeLit

open Filter Topology Classical

/-- `b_j(p,2) = b_j(p,1)² - 2 ω_j(p)` at `p ∤ N`, from `log_factor` (`ℓ = 1, 2`), `one`, and the
Hecke relation. -/
theorem b_two_eq {m N : ℕ} (A : ArithData m) (hone : ∀ j : Fin m, A.lam j 1 = 1)
    (hlog : ∀ (j : Fin m) (p ℓ : ℕ), p.Prime → 1 ≤ ℓ →
      (ℓ : ℂ) * A.lam j (p ^ ℓ) = ∑ s ∈ Finset.Icc 1 ℓ, A.b j p s * A.lam j (p ^ (ℓ - s)))
    (ω : Fin m → DirichletCharacter ℂ N)
    (hHecke : ∀ (j : Fin m) (p : ℕ), p.Prime → ¬ p ∣ N →
      A.lam j p ^ 2 - A.lam j (p ^ 2) = ω j (p : ZMod N))
    (j : Fin m) (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    A.b j p 2 = A.b j p 1 * A.b j p 1 - 2 * ω j (p : ZMod N) := by
  have h1 := hlog j p 1 hp le_rfl
  have h2 := hlog j p 2 hp (by norm_num)
  have hI : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [Nat.cast_one, one_mul, pow_one, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, pow_zero, hone j, mul_one] at h1
  rw [hI, Finset.sum_pair (by norm_num)] at h2
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, pow_zero, hone j, mul_one] at h2
  have hH := hHecke j p hp hpN
  linear_combination (-1 : ℂ) * h2 - 2 * hH + (A.b j p 1 + 2 * A.lam j p) * h1

/-- A bounded sequence over the primes is summable against `p^{-(1+w)}` for `Re w > 0`. -/
theorem summable_primes_cpow {w : ℂ} (hw : 0 < w.re) (g : Nat.Primes → ℂ) (C : ℝ)
    (hg : ∀ p : Nat.Primes, ‖g p‖ ≤ C) :
    Summable (fun p : Nat.Primes => g p / (p : ℂ) ^ (1 + w)) := by
  refine Summable.of_norm_bounded
    ((Nat.Primes.summable_rpow (r := -(1 + w.re)) |>.mpr (by linarith)).mul_left C) ?_
  intro (p : Nat.Primes)
  have hp0 : 0 < (p : ℕ) := p.prop.pos
  rw [norm_div, Complex.norm_natCast_cpow_of_pos hp0, div_eq_mul_inv,
    ← Real.rpow_neg (Nat.cast_nonneg _)]
  simp only [Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (hg p) (by positivity)

/-- **orth₃ with the κ formula, derived** from `one`, `bound`, `log_factor`, `orth₂ j j`, the Hecke
relation and the Dirichlet statement at level `N`. -/
theorem orth3_of_hecke {m N : ℕ} (hN : 0 < N) (A : ArithData m)
    (hone : ∀ j : Fin m, A.lam j 1 = 1)
    (hbound : ∀ (j : Fin m) (p ℓ : ℕ), p.Prime → 1 ≤ ℓ → ‖A.b j p ℓ‖ ≤ A.H)
    (hlog : ∀ (j : Fin m) (p ℓ : ℕ), p.Prime → 1 ≤ ℓ →
      (ℓ : ℂ) * A.lam j (p ^ ℓ) = ∑ s ∈ Finset.Icc 1 ℓ, A.b j p s * A.lam j (p ^ (ℓ - s)))
    (horth₂ : ∀ j : Fin m, HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, A.b j p 1 * A.b j p 1 / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => if A.isReal j then Complex.log (1 / w) else 0))
    (ω : Fin m → DirichletCharacter ℂ N)
    (hHecke : ∀ (j : Fin m) (p : ℕ), p.Prime → ¬ p ∣ N →
      A.lam j p ^ 2 - A.lam j (p ^ 2) = ω j (p : ZMod N))
    (hDir : ∀ χ : DirichletCharacter ℂ N, HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, χ (p : ZMod N) / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => if χ = 1 then Complex.log (1 / w) else 0))
    (j : Fin m) :
    HolEquivAtZero (fun w : ℂ => ∑' p : Nat.Primes, A.b j p 2 / (p : ℂ) ^ (1 + w))
      (fun w : ℂ =>
        ((((if A.isReal j then 1 else 0) - 2 * (if ω j = 1 then 1 else 0) : ℝ)) : ℂ) *
          Complex.log (1 / w)) := by
  obtain ⟨(r₂ : ℝ), (hr₂ : r₂ > 0), (G₂ : ℂ → ℂ),
    (hG₂d : DifferentiableOn ℂ G₂ (Metric.ball 0 r₂)), hG₂⟩ := horth₂ j
  obtain ⟨(r₃ : ℝ), (hr₃ : r₃ > 0), (G₃ : ℂ → ℂ),
    (hG₃d : DifferentiableOn ℂ G₃ (Metric.ball 0 r₃)), hG₃⟩ := hDir (ω j)
  -- the finitely many primes dividing `N`
  let T : Finset Nat.Primes := N.primeFactors.subtype Nat.Prime
  let e : Nat.Primes → ℂ := fun p : Nat.Primes =>
    A.b j p 2 - (A.b j p 1 * A.b j p 1 - 2 * ω j ((p : ℕ) : ZMod N))
  have he : ∀ p : Nat.Primes, p ∉ T → e p = 0 := by
    intro (p : Nat.Primes) (hp : p ∉ T)
    have hpN : ¬ (p : ℕ) ∣ N := by
      intro (hd : (p : ℕ) ∣ N)
      exact hp (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.prop, hd, hN.ne'⟩))
    simp only [e, b_two_eq A hone hlog ω hHecke j p p.prop hpN, sub_self]
  let E : ℂ → ℂ := fun w : ℂ => ∑ p ∈ T, e p / (p : ℂ) ^ (1 + w)
  have hEd : Differentiable ℂ E := by
    intro (w : ℂ)
    refine DifferentiableAt.fun_sum fun (p : Nat.Primes) (_ : p ∈ T) => ?_
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    refine (differentiableAt_const _).div ?_ (by simp [hp0])
    exact ((differentiableAt_const _).add differentiableAt_id).const_cpow (Or.inl hp0)
  refine ⟨min r₂ r₃, lt_min hr₂ hr₃, fun w : ℂ => G₂ w - 2 * G₃ w + E w, ?_, ?_⟩
  · exact ((hG₂d.mono (Metric.ball_subset_ball (min_le_left _ _))).sub
      ((hG₃d.mono (Metric.ball_subset_ball (min_le_right _ _))).const_mul 2)).add
      hEd.differentiableOn
  · intro (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) (min r₂ r₃)) (hwre : 0 < w.re)
    have e₂ := hG₂ w (Metric.ball_subset_ball (min_le_left _ _) hw) hwre
    have e₃ := hG₃ w (Metric.ball_subset_ball (min_le_right _ _) hw) hwre
    have hs₁ : Summable (fun p : Nat.Primes => A.b j p 1 * A.b j p 1 / (p : ℂ) ^ (1 + w)) :=
      summable_primes_cpow hwre _ ((A.H : ℝ) * A.H) fun (p : Nat.Primes) => by
        rw [norm_mul]
        exact mul_le_mul (hbound j p 1 p.prop le_rfl) (hbound j p 1 p.prop le_rfl)
          (norm_nonneg _) (Nat.cast_nonneg _)
    have hs₂ : Summable (fun p : Nat.Primes => ω j ((p : ℕ) : ZMod N) / (p : ℂ) ^ (1 + w)) :=
      summable_primes_cpow hwre _ 1 fun (p : Nat.Primes) => DirichletCharacter.norm_le_one _ _
    have hsplit : (fun p : Nat.Primes => A.b j p 2 / (p : ℂ) ^ (1 + w)) =
        fun p : Nat.Primes => A.b j p 1 * A.b j p 1 / (p : ℂ) ^ (1 + w) -
          2 * (ω j ((p : ℕ) : ZMod N) / (p : ℂ) ^ (1 + w)) + e p / (p : ℂ) ^ (1 + w) := by
      funext (p : Nat.Primes); simp only [e]; ring
    have hT : ∑' p : Nat.Primes, e p / (p : ℂ) ^ (1 + w) = E w :=
      tsum_eq_sum fun (p : Nat.Primes) (hp : p ∉ T) => by simp [he p hp]
    have hsE : Summable (fun p : Nat.Primes => e p / (p : ℂ) ^ (1 + w)) :=
      summable_of_ne_finset_zero fun (p : Nat.Primes) (hp : p ∉ T) => by simp [he p hp]
    beta_reduce at e₂ e₃ ⊢
    rw [hsplit, (hs₁.sub (hs₂.mul_left 2)).tsum_add hsE, hs₁.tsum_sub (hs₂.mul_left 2),
      tsum_mul_left, hT, ← e₂, ← e₃]
    split_ifs <;> push_cast <;> ring

end HeckeLit

open Classical
open scoped MatrixGroups

noncomputable section

/-- **Round 5d, `HeckeLit.lean`.** The κ computation of Lemma 3.1: `NewformInputsHecke` gives
`NewformInputsLit`, with `κ_j = 1_{j real} - 2·1_{ω_j principal}` set by definition and `orth₃`
derived by `HeckeLit.orth3_of_hecke`. -/
theorem heckeToLit : HeckeToLit := by
  intro (hD : DirichletPrimeSum) (N : ℕ) (k : ℤ) (hN : 0 < N) (hnf : NewformInputsHecke N k)
  obtain ⟨(m : ℕ), (A : ArithData m), (r : Fin m → ℕ), (h : (j : Fin m) → Fin (r j) → ℕ),
    (ω : Fin m → DirichletCharacter ℂ N), (hA : A.HypLit),
    (hHecke : ∀ (j : Fin m) (p : ℕ), p.Prime → ¬ p ∣ N →
      A.lam j p ^ 2 - A.lam j (p ^ 2) = ω j (p : ZMod N)),
    (hr : ∀ j : Fin m, 0 < r j), (hh : ∀ (j : Fin m) (l : Fin (r j)), 0 < h j l),
    (hinj : ∀ j : Fin m, Function.Injective (h j)), hdec⟩ := hnf
  let A' : ArithData m :=
    { A with κ := fun j : Fin m =>
        (if A.isReal j then 1 else 0) - 2 * (if ω j = 1 then 1 else 0) }
  have horth₂ : ∀ j : Fin m, HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, A.b j p 1 * A.b j p 1 / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => if A.isReal j then Complex.log (1 / w) else 0) := by
    intro (j : Fin m)
    simpa only [true_and] using hA.orth₂ j j
  have hA' : A'.Hyp :=
    { one := hA.one
      mult := hA.mult
      real := hA.real
      bound := hA.bound
      log_factor := hA.log_factor
      orth₁ := hA.orth₁
      orth₂ := hA.orth₂
      orth₃ := fun j : Fin m =>
        HeckeLit.orth3_of_hecke hN A hA.one hA.bound hA.log_factor horth₂ ω hHecke (hD N hN) j }
  exact ⟨m, A', r, h, ω, hA', fun j : Fin m => rfl, hr, hh, hinj, hdec⟩

/-- **Theorem 1.1**, under `DirichletPrimeSum` and the Hecke form `NewformInputsHeckeAll` of its
hypothesis. -/
theorem theorem_1_1_of_newformHecke (hD : DirichletPrimeSum) (hnf : NewformInputsHeckeAll) :
    Theorem_1_1 :=
  theorem_1_1_of_newformLit
    (fun (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (N : ℕ) (hN : 0 < N) =>
      heckeToLit hD N k hN (hnf k hk hk2 N hN))

/-- **Corollary 1.3**, under `DirichletPrimeSum` and the Hecke form `NewformInputsHeckeAll` of the
hypothesis of Theorem 1.1 (needed for part (i)). -/
theorem corollary_1_3_of_newformHecke (hD : DirichletPrimeSum) (hnf : NewformInputsHeckeAll) :
    Corollary_1_3 :=
  corollary_1_3_of_newformLit
    (fun (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (N : ℕ) (hN : 0 < N) =>
      heckeToLit hD N k hN (hnf k hk hk2 N hN))

end

end LocalSigns
