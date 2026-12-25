import LocalSigns.Interfaces5a

set_option autoImplicit false

/-!
# From auxiliary weights to Theorem 2.1

The two inputs to the single-window argument are `AuxSignChanges` and
`SampleTransfer`. The many-window argument also uses `BlocksFromWindows`.
-/

open LocalSigns Filter Topology Set

namespace LocalSigns.Theorem21

/-- `dirComb` only sees `χ(n)` for `n ≥ 1`. -/
lemma dirComb_congr {m : ℕ} (A : ArithData m) (W : KernelData m)
    (u : (j : Fin m) → Fin (W.r j) → ℂ) (χ χ' : ℕ → ℤ) (h : ∀ n : ℕ, 1 ≤ n → χ n = χ' n) :
    dirComb A W u χ = dirComb A W u χ' := by
  have h' : ∀ n : ℕ, χ (n + 1) = χ' (n + 1) := fun n : ℕ => h (n + 1) (by omega)
  funext x
  simp only [dirComb, kernelSum, h']

/-- (2.7) of `Theorem_2_1` from `AuxSignChanges` and `SampleTransfer`. -/
theorem eq27 (hA : AuxSignChanges) (hS : SampleTransfer) :
    ∀ (m : ℕ) (A : ArithData m) (W : KernelData m), A.Hyp → W.Hyp A → ∀ s : Sample,
    ∀ (T : ℝ → ℝ), Admissible T → ∀ c d : ℝ, 0 < c → c < d →
      TendstoInProbTop s.points fun (X : ℝ) (D : ℤ) =>
        ⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0),
          signChanges (dirComb A W u (s.char D)) (windowI c d (T X)) := by
  intro m A W hAH hW s T hT c d hc hcd B
  refine hS s (fun (X : ℝ) (χ : ℕ → ℤ) =>
      (⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0),
        signChanges (dirComb A W u χ) (windowI c d (T X))) ≤ (B : ℕ∞)) ?_ ?_
  · intro X χ χ' h
    simp only [dirComb_congr A W _ χ χ' h]
  · intro C₀ w hw
    -- the two `Finset.filter`s carry different `Decidable` instances (classical in
    -- `SampleTransfer`, the instance of `≤` on `ℕ∞` in `AuxSignChanges`)
    convert hA m A W hAH hW C₀ T w hT hw c d hc hcd B using 4

/-- The infimum over directions is monotone and superadditive on ordered sets. -/
lemma inf_mono {m : ℕ} (A : ArithData m) (W : KernelData m) (χ : ℕ → ℤ) (I J : Set ℝ)
    (hIJ : I ⊆ J) :
    (⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0),
        signChanges (dirComb A W u χ) I) ≤
      ⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0),
        signChanges (dirComb A W u χ) J :=
  iInf₂_mono fun (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0) =>
    signChanges_mono hIJ

lemma inf_superadd {m : ℕ} (A : ArithData m) (W : KernelData m) (χ : ℕ → ℤ) (I J : Set ℝ)
    (hIJ : ∀ x ∈ I, ∀ y ∈ J, x < y) :
    (⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0),
        signChanges (dirComb A W u χ) I) +
      (⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0),
        signChanges (dirComb A W u χ) J) ≤
      ⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0),
        signChanges (dirComb A W u χ) (I ∪ J) :=
  le_iInf₂ fun (u : (j : Fin m) → Fin (W.r j) → ℂ) (hu : u ∈ directions A W ∧ u ≠ 0) =>
    (add_le_add (iInf₂_le u hu) (iInf₂_le u hu)).trans (add_le_signChanges_union hIJ)

/-- `Theorem_2_1` from the three round-5a targets of blocks A and T. -/
theorem theorem_2_1_of (hA : AuxSignChanges) (hS : SampleTransfer) (hB : BlocksFromWindows) :
    Theorem_2_1 := by
  intro m A W hAH hW s
  refine ⟨eq27 hA hS m A W hAH hW s, ?_⟩
  intro Tm Tp hTm hTp hratio
  exact hB s.points (fun (X : ℝ) (D : ℤ) (I : Set ℝ) =>
      ⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0),
        signChanges (dirComb A W u (s.char D)) I)
    (fun (X : ℝ) (D : ℤ) (I J : Set ℝ) (hIJ : I ⊆ J) => inf_mono A W (s.char D) I J hIJ)
    (fun (X : ℝ) (D : ℤ) (I J : Set ℝ) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x < y) =>
      inf_superadd A W (s.char D) I J hIJ)
    (fun (T : ℝ → ℝ) (hT : Admissible T) =>
      eq27 hA hS m A W hAH hW s T hT 1 2 one_pos one_lt_two)
    Tm Tp hTm hTp hratio


end LocalSigns.Theorem21

