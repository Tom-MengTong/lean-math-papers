import LocalSigns.Interfaces5e
import LocalSigns.Final
set_option autoImplicit false

/-!
# Round 5e: the (2.1) step of Lemma 3.1

`LocalToHecke` (`Interfaces5e.lean`): `NewformInputsLocal` gives `NewformInputsHecke`. At each
prime `p` choose the local parameters `α_p, β_p` of clause 3 (and `0` at non-primes), and set
`b_j(p,ℓ) = α_p^ℓ + β_p^ℓ` at primes, `0` elsewhere, `H = 2`, `κ = 0` (`κ` is not used by
`HypLit`; `HeckeToLit` resets it by the formula). Then:
- `one`: `λ_j(1) = λ_j(2^0) = h_0 = 1`;
- `bound`: `|α^ℓ + β^ℓ| ≤ |α|^ℓ + |β|^ℓ ≤ 2`;
- `log_factor`: Newton's identity in two variables, `ℓ h_ℓ = ∑_{s=1}^ℓ (α^s + β^s) h_{ℓ-s}`;
- `orth₁`, `orth₂`: `b_j(p,1) = α + β = h_1 = λ_j(p)`, so clause 4 is the same statement;
- the Hecke relation: `λ(p)² - λ(p²) = (α+β)² - (α² + αβ + β²) = αβ = ω_j(p)` at `p ∤ N`.

See `theorem_1_1_of_newformLocal` and `corollary_1_3_of_newformLocal` below.
-/

namespace LocalSigns

namespace LocalHecke

theorem localCoeff_zero (α β : ℂ) : localCoeff α β 0 = 1 := by simp [localCoeff]

theorem localCoeff_one (α β : ℂ) : localCoeff α β 1 = α + β := by
  simp [localCoeff, Finset.sum_range_succ]; ring

theorem localCoeff_two (α β : ℂ) : localCoeff α β 2 = α ^ 2 + α * β + β ^ 2 := by
  simp [localCoeff, Finset.sum_range_succ]; ring

theorem localCoeff_succ (α β : ℂ) (n : ℕ) :
    localCoeff α β (n + 1) = β * localCoeff α β n + α ^ (n + 1) := by
  rw [localCoeff, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, localCoeff,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun (i : ℕ) (hi : i ∈ Finset.range (n + 1)) => ?_
  have hin : n + 1 - i = n - i + 1 := by
    have hi' : i < n + 1 := Finset.mem_range.1 hi; omega
  rw [hin, pow_succ]; ring

/-- `∑_{s < n+1} β^{s+1} α^{n-s} = h_{n+1} - α^{n+1}`. -/
theorem sum_reflect (α β : ℂ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), β ^ (s + 1) * α ^ (n - s) =
      localCoeff α β (n + 1) - α ^ (n + 1) := by
  rw [localCoeff, Finset.sum_range_succ (fun i : ℕ => α ^ i * β ^ (n + 1 - i)) (n + 1),
    Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right,
    ← Finset.sum_range_reflect (fun s : ℕ => β ^ (s + 1) * α ^ (n - s)) (n + 1)]
  refine Finset.sum_congr rfl fun (i : ℕ) (hi : i ∈ Finset.range (n + 1)) => ?_
  have hi' : i < n + 1 := Finset.mem_range.1 hi
  have h1 : n + 1 - 1 - i + 1 = n + 1 - i := by omega
  have h2 : n - (n + 1 - 1 - i) = i := by omega
  simp only [h1, h2]
  rw [mul_comm]

/-- **Newton's identity in two variables**, indexed by `s + 1` for `s ∈ range ℓ`. -/
theorem newton_range (α β : ℂ) (ℓ : ℕ) :
    (ℓ : ℂ) * localCoeff α β ℓ =
      ∑ s ∈ Finset.range ℓ, (α ^ (s + 1) + β ^ (s + 1)) * localCoeff α β (ℓ - 1 - s) := by
  refine Nat.rec (motive := fun (ℓ : ℕ) => (ℓ : ℂ) * localCoeff α β ℓ =
      ∑ s ∈ Finset.range ℓ, (α ^ (s + 1) + β ^ (s + 1)) * localCoeff α β (ℓ - 1 - s))
    (by simp) (fun (n : ℕ) (ih : (n : ℂ) * localCoeff α β n =
      ∑ s ∈ Finset.range n, (α ^ (s + 1) + β ^ (s + 1)) * localCoeff α β (n - 1 - s)) => ?_) ℓ
  · rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, localCoeff_zero, mul_one]
    have hs : ∀ s : ℕ, s ∈ Finset.range n →
        (α ^ (s + 1) + β ^ (s + 1)) * localCoeff α β (n + 1 - 1 - s) =
          β * ((α ^ (s + 1) + β ^ (s + 1)) * localCoeff α β (n - 1 - s)) +
            α ^ (s + 1) * α ^ (n - s) + β ^ (s + 1) * α ^ (n - s) := by
      intro (s : ℕ) (hsn : s ∈ Finset.range n)
      have hsn' : s < n := Finset.mem_range.1 hsn
      rw [show n + 1 - 1 - s = (n - 1 - s) + 1 by omega, localCoeff_succ,
        show n - 1 - s + 1 = n - s by omega]
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← ih]
    have hα : ∑ s ∈ Finset.range n, α ^ (s + 1) * α ^ (n - s) = (n : ℂ) * α ^ (n + 1) := by
      rw [Finset.sum_congr rfl fun (s : ℕ) (hsn : s ∈ Finset.range n) => by
        rw [← pow_add, show s + 1 + (n - s) = n + 1 by
          have hsn' : s < n := Finset.mem_range.1 hsn; omega]]
      simp
    have hβ : ∑ s ∈ Finset.range (n + 1), β ^ (s + 1) * α ^ (n - s) =
        localCoeff α β (n + 1) - α ^ (n + 1) := sum_reflect α β n
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hβ
    rw [hα]
    have hsucc : localCoeff α β (n + 1) = β * localCoeff α β n + α ^ (n + 1) :=
      localCoeff_succ α β n
    push_cast
    linear_combination (-1 : ℂ) * hβ + (n : ℂ) * hsucc

/-- **Newton's identity in two variables**, in the `Icc` form of `log_factor`:
`ℓ h_ℓ = ∑_{s=1}^{ℓ} (α^s + β^s) h_{ℓ-s}`. -/
theorem newton_Icc (α β : ℂ) (ℓ : ℕ) :
    (ℓ : ℂ) * localCoeff α β ℓ =
      ∑ s ∈ Finset.Icc 1 ℓ, (α ^ s + β ^ s) * localCoeff α β (ℓ - s) := by
  rw [newton_range]
  have hI : Finset.Icc 1 ℓ =
      Finset.map ⟨fun (x : ℕ) => x + 1, add_left_injective 1⟩ (Finset.range ℓ) := by
    ext (x : ℕ)
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro (hx : 1 ≤ x ∧ x ≤ ℓ); exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨(y : ℕ), (hy : y < ℓ), rfl⟩; omega
  rw [hI, Finset.sum_map]
  refine Finset.sum_congr rfl fun (s : ℕ) (hs : s ∈ Finset.range ℓ) => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [show ℓ - 1 - s = ℓ - (s + 1) by omega]

/-- `|α^ℓ + β^ℓ| ≤ 2` for `|α|, |β| ≤ 1`. -/
theorem norm_pow_add_pow_le (α β : ℂ) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (ℓ : ℕ) :
    ‖α ^ ℓ + β ^ ℓ‖ ≤ ((2 : ℕ) : ℝ) :=
  calc ‖α ^ ℓ + β ^ ℓ‖ ≤ ‖α‖ ^ ℓ + ‖β‖ ^ ℓ := (norm_add_le _ _).trans (by rw [norm_pow, norm_pow])
    _ ≤ 1 + 1 := add_le_add (pow_le_one₀ (norm_nonneg _) hα) (pow_le_one₀ (norm_nonneg _) hβ)
    _ = ((2 : ℕ) : ℝ) := by norm_num

end LocalHecke

open LocalHecke

/-- **Round 5e.** The (2.1) step of Lemma 3.1: `NewformInputsLocal` gives `NewformInputsHecke`,
with `b_j(p,ℓ) = α_p^ℓ + β_p^ℓ` and `H = 2`. -/
theorem localToHecke : LocalToHecke := by
  intro (N : ℕ) (k : ℤ) (hL : NewformInputsLocal N k)
  classical
  obtain ⟨(m : ℕ), (lam : Fin m → ℕ → ℂ), (isReal : Fin m → Prop), (r : Fin m → ℕ),
    (h : (j : Fin m) → Fin (r j) → ℕ), (ω : Fin m → DirichletCharacter ℂ N),
    (hmult : ∀ (j : Fin m) (a n : ℕ), Nat.Coprime a n → lam j (a * n) = lam j a * lam j n),
    (hreal : ∀ j : Fin m, isReal j → ∀ n : ℕ, (lam j n).im = 0),
    (hloc : ∀ (j : Fin m) (p : ℕ), p.Prime → ∃ α β : ℂ, ‖α‖ ≤ 1 ∧ ‖β‖ ≤ 1 ∧
      (¬ p ∣ N → α * β = ω j (p : ZMod N)) ∧ ∀ ℓ : ℕ, lam j (p ^ ℓ) = localCoeff α β ℓ),
    (h₁ : ∀ i j : Fin m, HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, lam i p * (starRingEnd ℂ) (lam j p) / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => if i = j then Complex.log (1 / w) else 0)),
    (h₂ : ∀ i j : Fin m, HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, lam i p * lam j p / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => if i = j ∧ isReal j then Complex.log (1 / w) else 0)),
    (hr : ∀ j : Fin m, 0 < r j), (hh : ∀ (j : Fin m) (l : Fin (r j)), 0 < h j l),
    (hinj : ∀ j : Fin m, Function.Injective (h j)), hspan⟩ := hL
  -- the local parameters, chosen classically at primes, `0` elsewhere
  let α : Fin m → ℕ → ℂ := fun (j : Fin m) (p : ℕ) =>
    if hp : p.Prime then (hloc j p hp).choose else 0
  let β : Fin m → ℕ → ℂ := fun (j : Fin m) (p : ℕ) =>
    if hp : p.Prime then (hloc j p hp).choose_spec.choose else 0
  have hspec : ∀ (j : Fin m) (p : ℕ), p.Prime → ‖α j p‖ ≤ 1 ∧ ‖β j p‖ ≤ 1 ∧
      (¬ p ∣ N → α j p * β j p = ω j (p : ZMod N)) ∧
      ∀ ℓ : ℕ, lam j (p ^ ℓ) = localCoeff (α j p) (β j p) ℓ := by
    intro (j : Fin m) (p : ℕ) (hp : p.Prime)
    simp only [α, β, dite_eq_left hp]
    exact (hloc j p hp).choose_spec.choose_spec
  let A : ArithData m :=
    { lam := lam
      isReal := isReal
      b := fun (j : Fin m) (p ℓ : ℕ) => if p.Prime then α j p ^ ℓ + β j p ^ ℓ else 0
      H := 2
      κ := fun _ : Fin m => 0 }
  have hb : ∀ (j : Fin m) (p ℓ : ℕ), p.Prime → A.b j p ℓ = α j p ^ ℓ + β j p ^ ℓ :=
    fun (j : Fin m) (p : ℕ) (ℓ : ℕ) (hp : p.Prime) => ite_eq_left hp
  have hb1 : ∀ (j : Fin m) (p : Nat.Primes), A.b j p 1 = lam j p := by
    intro (j : Fin m) (p : Nat.Primes)
    rw [hb j p 1 p.2, pow_one, pow_one, ← localCoeff_one, ← (hspec j p p.2).2.2.2 1, pow_one]
  refine ⟨m, A, r, h, ω, ?_, ?_, hr, hh, hinj, hspan⟩
  · refine ⟨?_, hmult, hreal, ?_, ?_, ?_, ?_⟩
    · -- `one`, at `ℓ = 0`
      intro (j : Fin m)
      have h0 : lam j (2 ^ 0) = localCoeff (α j 2) (β j 2) 0 := (hspec j 2 Nat.prime_two).2.2.2 0
      rw [pow_zero, localCoeff_zero] at h0
      exact h0
    · -- `bound`, with `H = 2`
      intro (j : Fin m) (p : ℕ) (ℓ : ℕ) (hp : p.Prime) (_hℓ : 1 ≤ ℓ)
      rw [hb j p ℓ hp]
      exact norm_pow_add_pow_le (α j p) (β j p) (hspec j p hp).1 (hspec j p hp).2.1 ℓ
    · -- `log_factor`, by Newton's identity
      intro (j : Fin m) (p : ℕ) (ℓ : ℕ) (hp : p.Prime) (_hℓ : 1 ≤ ℓ)
      have hlam : ∀ ℓ' : ℕ, lam j (p ^ ℓ') = localCoeff (α j p) (β j p) ℓ' :=
        (hspec j p hp).2.2.2
      show (ℓ : ℂ) * lam j (p ^ ℓ) = ∑ s ∈ Finset.Icc 1 ℓ, A.b j p s * lam j (p ^ (ℓ - s))
      rw [hlam, newton_Icc]
      refine Finset.sum_congr rfl fun (s : ℕ) (_hs : s ∈ Finset.Icc 1 ℓ) => ?_
      rw [hb j p s hp, hlam]
    · -- `orth₁`, since `b_j(p,1) = λ_j(p)`
      intro (i : Fin m) (j : Fin m)
      simp only [hb1]
      exact h₁ i j
    · -- `orth₂`, since `b_j(p,1) = λ_j(p)`
      intro (i : Fin m) (j : Fin m)
      simp only [hb1]
      exact h₂ i j
  · -- the Hecke relation: `λ(p)² - λ(p²) = αβ = ω_j(p)`
    intro (j : Fin m) (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N)
    obtain ⟨-, -, (hαβ : ¬ p ∣ N → α j p * β j p = ω j (p : ZMod N)),
      (hlam : ∀ ℓ : ℕ, lam j (p ^ ℓ) = localCoeff (α j p) (β j p) ℓ)⟩ := hspec j p hp
    have h1 : lam j (p ^ 1) = localCoeff (α j p) (β j p) 1 := hlam 1
    rw [pow_one, localCoeff_one] at h1
    show lam j p ^ 2 - lam j (p ^ 2) = ω j (p : ZMod N)
    rw [h1, hlam 2, localCoeff_two, ← hαβ hpN]
    ring

/-- **Theorem 1.1**, under the explicit hypothesis `NewformInputsLocalAll`. -/
theorem theorem_1_1_of_newformLocal (hnf : NewformInputsLocalAll) : Theorem_1_1 :=
  theorem_1_1_of_newformInputsHecke
    fun (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (N : ℕ) (hN : 0 < N) =>
      localToHecke N k (hnf k hk hk2 N hN)

/-- **Corollary 1.3**, under the explicit hypothesis `NewformInputsLocalAll`. -/
theorem corollary_1_3_of_newformLocal (hnf : NewformInputsLocalAll) : Corollary_1_3 :=
  corollary_1_3_of_newformInputsHecke
    fun (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (N : ℕ) (hN : 0 < N) =>
      localToHecke N k (hnf k hk hk2 N hN)

end LocalSigns
