import SievePool

/-! Exact cancellation over every complete period of an odd squarefree
Jacobi symbol, and an incomplete-period estimate independent of the length. -/

open Finset QuadraticLargeSieve.HeathBrownDyadic

namespace FourSelmer

noncomputable def J (g N : ℕ) : ℝ := (jacobiSym (g : ℤ) N : ℝ)

theorem J_le (g N : ℕ) : J g N ≤ 1 := by
  unfold J
  rcases jacobiSym.trichotomy g N with e|e|e <;> norm_num [e]

theorem J_sq_le (g N : ℕ) : J g N ^ 2 ≤ 1 := by
  unfold J
  rcases jacobiSym.trichotomy g N with e|e|e <;> norm_num [e]

/-- Full periods vanish by applying the sieve library's Fourier covariance
at frequency zero. The condition N > 1 is essential. -/
theorem jacobi_sum_zero {N : ℕ} [NeZero N] (hn : 1 < N) (hs : Squarefree N) (ho : Odd N) :
    ∑ x : ZMod N, J x.val N = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hz : residueJacobi N 0 = 0 := by
    simpa [jacobiSym.zero_left hn] using (residue_int (N:=N) (0:ℤ))
  have h := squarefree_pull N hs ho 0 (fun _ => 1)
  simp only [mul_one,hz,zero_mul] at h
  apply Complex.ofReal_injective
  simpa [residueJacobi,QuadraticLargeSieve.symbol,J] using h

theorem J_residue {N : ℕ} [NeZero N] (k : ℕ) :
    J (k : ZMod N).val N = J k N := by
  unfold J
  rw [ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]

private theorem zero_shift {N : ℕ} [NeZero N] (hn : 1 < N)
    (hs : Squarefree N) (ho : Odd N) (a : ℕ) :
    ∑ k ∈ range N, J (a+k) N = 0 := by
  let f := fun x : ZMod N => J x.val N
  have h : ∑ x : ZMod N, f ((a : ZMod N)+x) = 0 :=
    (Equiv.sum_comp (Equiv.addLeft (a : ZMod N)) f).trans (jacobi_sum_zero hn hs ho)
  have he (i : Fin N) : ZMod.finEquiv N i = (i.val : ZMod N) := by
    cases N with
    | zero => exact Fin.elim0 i
    | succ n => exact (ZMod.natCast_zmod_val (n:=n+1) (i : ZMod (n+1))).symm
  rw [← Fin.sum_univ_eq_sum_range (fun k => J (a+k) N)]
  rw [← h]
  refine (sum_congr rfl (g := fun i : Fin N => f ((a : ZMod N) + ZMod.finEquiv N i)) ?_).trans
    ((ZMod.finEquiv N).toEquiv.sum_comp (fun x => f ((a : ZMod N)+x)))
  intro i _
  rw [he, ← Nat.cast_add]
  exact (J_residue _).symm

/-- Any natural interval. Removing complete blocks costs at most one period. -/
theorem period_bound {N : ℕ} (hn : 1 < N) (hs : Squarefree N)
    (ho : Odd N) (a T : ℕ) : ∑ k ∈ range T, J (a+k) N ≤ (N : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  induction T using Nat.strong_induction_on generalizing a with
  | ind T ih =>
    by_cases hT : N ≤ T
    · rw [← Nat.add_sub_of_le hT, sum_range_add, zero_shift hn hs ho, zero_add]
      simp_rw [← add_assoc]
      exact ih (T-N) (by omega) (a+N)
    · calc
        _ ≤ ∑ _ ∈ range T, (1 : ℝ) := sum_le_sum fun k _ => J_le _ _
        _ = (T : ℝ) := by simp
        _ ≤ _ := Nat.cast_le.mpr (by omega)

#print axioms jacobi_sum_zero
#print axioms period_bound
end FourSelmer
