import LocalSigns

open LocalSigns Real Set Filter Topology Classical
open scoped ENNReal
noncomputable section

-- A single weight and level suffices for this conversion.
example (N : ℕ) (k : ℤ) (hN : 0 < N) (h : NewformInputsLocal N k) :
    NewformInputs N k :=
  newformLitToInputs N k
    (heckeToLit dirichletPrimeSum_holds N k hN (localToHecke N k h))

example (k : ℤ) (hk : Even k) (hk' : 2 ≤ k) (N : ℕ) (hN : 0 < N)
    (hne : ∃ f ∈ realCuspForms N k, f ≠ 0)
    (M a : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M)
    (T : ℝ → ℝ) (hT : Admissible T) (c d : ℝ) (hc : 0 < c) (hd : c < d)
    (h : NewformInputsLocalAll) :
    TendstoInProbTop (Sample.prime M a hM ha).points (fun X P =>
      ⨅ (f) (_ : f ∈ realCuspForms N k ∧ f ≠ 0),
        signChanges (twistOnAxis (fun n => (fourierCoeff f n).re)
          ((Sample.prime M a hM ha).char P)) (Ioo (exp (-(d*T X))) (exp (-(c*T X))))) :=
  theorem_1_1_of_newformLocal h k hk hk' N hN hne M a hM ha T hT c d hc hd

example (s : Sample) (T : ℝ → ℝ) (ht : Admissible T) (c d : ℝ) (hc : 0 < c) (hd : c < d) :
    TendstoInProbTop s.points (fun X D =>
      ⨅ u : ℝ × ℝ, ⨅ (_ : u ≠ 0),
        signChanges (fun y => u.1 * sharpSum (s.char D) y + u.2 * smoothSum (s.char D) y)
          (Ioo (exp (c*T X)) (exp (d*T X)))) :=
  (theorem_1_2_holds s T ht c d hc hd).1

example (h : NewformInputsLocalAll) : Corollary_1_3_cusp :=
  fun α β hα hab hb => (corollary_1_3_of_newformLocal h α β hα hab hb).1

example : Corollary_1_3_charSums := corollary_1_3_charSums_holds
example : Corollary_1_3_sharpIntegers := corollary_1_3_sharpIntegers_holds

example (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) (s : Sample) :
    TendstoInProbTopDiv s.points
      (fun _ D => (signChangingZeros (fekete (s.char D) (s.conductor D))
        {t | exp (-(log (s.conductor D : ℝ) ^ b)) < 1-t ∧
             1-t < exp (-(log (s.conductor D : ℝ) ^ a))} : ℕ∞))
      (fun _ D => log (log (s.conductor D : ℝ))) :=
  corollary_1_3_fekete_holds a b ha hab hb s

example : Theorem_2_1 := theorem_2_1_holds
example {m : ℕ} {A : ArithData m} {W : KernelData m} (hw : W.Hyp A)
    (j : Fin m) (l : Fin (W.r j)) :
    ∃ ε : ℝ, 0 < ε ∧
      (fun y => W.K j l y - W.K0 j l) =O[𝓝[>] 0] fun y => y ^ ε :=
  hw.atZero j l

open scoped MatrixGroups
example (N : ℕ) (k : ℤ) :
    NewformInputsLocal N k ↔
    ∃ (m : ℕ) (L : Fin m → ℕ → ℂ) (R : Fin m → Prop) (r : Fin m → ℕ)
      (h : ∀ j, Fin (r j) → ℕ) (ω : Fin m → DirichletCharacter ℂ N),
      (∀ j a b, Nat.Coprime a b → L j (a*b) = L j a * L j b) ∧
      (∀ j, R j → ∀ n, (L j n).im = 0) ∧
      (∀ j (p : ℕ), p.Prime → ∃ α β : ℂ, ‖α‖ ≤ 1 ∧ ‖β‖ ≤ 1 ∧
        (¬ p ∣ N → α*β = ω j (p : ZMod N)) ∧
        ∀ e : ℕ, L j (p^e) = ∑ i ∈ Finset.range (e+1), α^i * β^(e-i)) ∧
      (∀ i j, HolEquivAtZero
        (fun w => ∑' p : Nat.Primes, L i p * (starRingEnd ℂ) (L j p) / (p : ℂ)^(1+w))
        (fun w => if i = j then Complex.log (1/w) else 0)) ∧
      (∀ i j, HolEquivAtZero
        (fun w => ∑' p : Nat.Primes, L i p * L j p / (p : ℂ)^(1+w))
        (fun w => if i = j ∧ R j then Complex.log (1/w) else 0)) ∧
      (∀ j, 0 < r j) ∧ (∀ j l, 0 < h j l) ∧ (∀ j, Function.Injective (h j)) ∧
      ∀ f : CuspForm ((CongruenceSubgroup.Gamma1 N : Subgroup SL(2, ℤ)) :
          Subgroup (GL (Fin 2) ℝ)) k,
        ∃ C D : ∀ j, Fin (r j) → ℂ, ∀ n : ℕ, 1 ≤ n → fourierCoeff f n =
          ∑ j, ∑ l, if h j l ∣ n then
            (C j l * L j (n / h j l) + D j l * (starRingEnd ℂ) (L j (n / h j l))) *
              (((n / h j l : ℕ) : ℝ) ^ (((k : ℝ)-1)/2) : ℝ)
          else 0 := Iff.rfl
end
