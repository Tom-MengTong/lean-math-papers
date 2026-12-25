import LocalSigns.Interfaces5c

set_option autoImplicit false

/-!
# Block L, round 5c: the two elementary steps of the hypothesis of Theorem 1.1

`NewformLitToInputs` (`Interfaces5c.lean`): the literature form `NewformInputsLit` of the
hypothesis gives the bundled form `NewformInputs` of `Interfaces5b.lean`.

* `κ_j ≤ 1` is read off the formula `κ_j = 1_{j real} - 2·1_{ω_j principal}` of clause 1.
* For a real cusp form `f`, clause 2 gives `c, c'`. Taking real parts (the power factor is real)
  and using `Re(c' · conj λ) = Re(conj c' · λ)` merges each pair:
  `Re a_f(n) = ∑ [h ∣ n] Re((c + conj c') λ(n/h)) (n/h)^{(k-1)/2}`. The merged coefficient is
  made real at real indices by taking its real part there; since `λ_j` is real at real indices
  (`ArithData.Hyp.real`), this does not change `Re(C λ)`.

The reality of `f` is not used: the identity for `Re a_f(n)` holds for every cusp form. The three
facts that only pin down the data (choice of indices, nebentypus, `H = 2`) are not clauses of the
hypothesis; see the docstring of `Interfaces5c.lean`.
-/

namespace LocalSigns

open Classical
open scoped MatrixGroups

noncomputable section

/-- `Re(z λ + w conj λ) = Re((z + conj w) λ)`. -/
theorem re_mul_add_mul_conj (z w l : ℂ) :
    (z * l + w * (starRingEnd ℂ) l).re = ((z + (starRingEnd ℂ) w) * l).re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_im]
  ring

/-- **Round 5c, block L.** The literature form of the hypothesis of Theorem 1.1 gives the
bundled form: `κ_j ≤ 1` from the formula, and conjugate pairs merged by taking real parts. -/
theorem newformLitToInputs : NewformLitToInputs := by
  intro (N : ℕ) (k : ℤ) (hlit : NewformInputsLit N k)
  obtain ⟨(m : ℕ), (A : ArithData m), (r : Fin m → ℕ), (h : (j : Fin m) → Fin (r j) → ℕ),
    (ω : Fin m → DirichletCharacter ℂ N), (hA : A.Hyp),
    (hκ : ∀ j : Fin m,
      A.κ j = (if A.isReal j then 1 else 0) - 2 * (if ω j = 1 then 1 else 0)),
    (hr : ∀ j : Fin m, 0 < r j), (hh : ∀ (j : Fin m) (l : Fin (r j)), 0 < h j l),
    (hinj : ∀ j : Fin m, Function.Injective (h j)), hdec⟩ := hlit
  refine ⟨m, A, r, h, hA, ?_, hr, hh, hinj, ?_⟩
  · intro (j : Fin m)
    rw [hκ j]
    split_ifs <;> norm_num
  · intro (f : CuspForm ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) k) (_hf : f ∈ realCuspForms N k)
    obtain ⟨(c : (j : Fin m) → Fin (r j) → ℂ), (c' : (j : Fin m) → Fin (r j) → ℂ), hc⟩ := hdec f
    let C : (j : Fin m) → Fin (r j) → ℂ := fun (j : Fin m) (l : Fin (r j)) =>
      if A.isReal j then (((c j l + (starRingEnd ℂ) (c' j l)).re : ℝ) : ℂ)
      else c j l + (starRingEnd ℂ) (c' j l)
    refine ⟨C, ?_, ?_⟩
    · intro (j : Fin m) (hj : A.isReal j) (l : Fin (r j))
      simp only [C, hj, ite_true, Complex.ofReal_im]
    · intro (n : ℕ) (hn : 1 ≤ n)
      rw [hc n hn, Complex.re_sum]
      refine Finset.sum_congr rfl fun (j : Fin m) (_ : j ∈ Finset.univ) => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun (l : Fin (r j)) (_ : l ∈ Finset.univ) => ?_
      split_ifs with hdvd
      · rw [Complex.re_mul_ofReal, re_mul_add_mul_conj]
        congr 1
        by_cases hj : A.isReal j
        · have him : (A.lam j (n / h j l)).im = 0 := hA.real j hj (n / h j l)
          simp only [C, hj, ite_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him,
            mul_zero, sub_zero]
        · simp only [C, hj, ite_false]
      · simp

/-- **Theorem 1.1**, under the literature form `NewformInputsLitAll` of its hypothesis. -/
theorem theorem_1_1_of_newformLit (hnf : NewformInputsLitAll) : Theorem_1_1 :=
  theorem_1_1_of_newformInputs
    (fun (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (N : ℕ) (hN : 0 < N) =>
      newformLitToInputs N k (hnf k hk hk2 N hN))

/-- **Corollary 1.3**, under the literature form `NewformInputsLitAll` of the hypothesis of
Theorem 1.1 (needed for part (i)). -/
theorem corollary_1_3_of_newformLit (hnf : NewformInputsLitAll) : Corollary_1_3 :=
  corollary_1_3_of_newformInputs
    (fun (k : ℤ) (hk : Even k) (hk2 : 2 ≤ k) (N : ℕ) (hN : 0 < N) =>
      newformLitToInputs N k (hnf k hk hk2 N hN))

end

end LocalSigns
