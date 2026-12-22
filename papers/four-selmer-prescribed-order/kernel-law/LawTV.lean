import LawStep

open Finset
namespace FourSelmer.Flip
local notation "q" => ((2 : ℚ)⁻¹)

lemma tv_step (r N : ℕ) (h : r+2 < N) :
    ∑ j ∈ range N, |law r j - law (r+2) j| ≤ q^r := by
  calc
    _ ≤ ∑ j ∈ range N, (law (r+2) j - law r j + 2*q^(r+1)*law r j) := by
      apply sum_le_sum
      intro j _
      have h₁ := gain r j
      have h₂ : 0 ≤ q^(r+1)*law r j := mul_nonneg (by positivity) (law_nonneg r j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mass _ _ h, mass r N (by omega), pow_succ]
      ring

theorem same_parity (r s N : ℕ) (hs : r ≤ s) (hp : r%2 = s%2) (h : s < N) :
    ∑ j ∈ range N, |law r j - law s j| ≤ 4/3*(q^r - q^s) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = r + 2*n := ⟨(s-r)/2, by omega⟩
  clear hs hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at h ⊢
    have hi := ih (by omega)
    have ht := tv_step (r+2*n) N h
    apply le_trans (b := (∑ j ∈ range N, |law r j - law (r+2*n) j|) +
      ∑ j ∈ range N, |law (r+2*n) j - law (r+2*n+2) j|)
    · rw [← sum_add_distrib]
      exact sum_le_sum fun j _ => abs_sub_le _ _ _
    · apply (add_le_add hi ht).trans
      rw [pow_add _ (r+2*n)]
      apply le_of_eq; ring

#print axioms same_parity
end FourSelmer.Flip
