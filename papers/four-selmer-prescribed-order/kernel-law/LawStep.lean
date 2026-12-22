import PaperKernel
import Mathlib.Tactic.Linarith

/-! A one-sided comparison suffices for total variation. -/
noncomputable section
open Finset Matrix
namespace FourSelmer.Flip

lemma mass_aux {X : Type} [Finite X] [Nonempty X] (v : X → ℕ) (N : ℕ)
    (hv : ∀ x, v x < N) :
    ∑ j ∈ range N, (Nat.card {x : X // v x = j} : ℚ) / Nat.card X = 1 := by
  classical
  let _ := Fintype.ofFinite X
  have h : (Nat.card X : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := X)).ne'
  rw [← sum_div, div_eq_one_iff_eq h]
  have hc := card_eq_sum_card_fiberwise (s := (univ : Finset X))
    (f := v) (t := range N) (fun x _ => mem_range.mpr (hv x))
  rw [card_univ] at hc
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, hc, Nat.cast_sum]

lemma mass (r N : ℕ) (hN : r < N) : ∑ j ∈ range N, law r j = 1 := by
  let _ : Nonempty (Al r) := ⟨⟨0, by constructor <;> simp [Matrix.IsSymm]⟩⟩
  exact mass_aux (fun A : Al r => nul A.val) N (fun A =>
    lt_of_le_of_lt (A.val.finrank_ker_mulVecLin_le_card.trans_eq (Fintype.card_fin r)) hN)

lemma law_nonneg (r j : ℕ) : 0 ≤ law r j := by unfold law; positivity

local notation "q" => ((2 : ℚ)⁻¹)
lemma unit_gap (m : ℕ) : 0 < 1 - q^(m+1) := by
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

lemma gain (r j : ℕ) : (1-q^(r+1)) * law r j ≤ law (r+2) j := by
  by_cases h : j ≤ r ∧ j%2 = r%2
  · have hg : (r+2-j)/2 = (r-j)/2+1 := by omega
    have hD : D (r+2) = D r * (1-q^(r+1)) * (1-q^(r+2)) := by
      unfold D; rw [prod_range_succ, prod_range_succ _ r]
    have hE : E ((r+2-j)/2) = E ((r-j)/2)*(1-q^(r+2-j)) := by
      rw [hg, E, prod_range_succ, ← pow_mul, show 2*((r-j)/2+1) = r+2-j by omega]; rfl
    have hc : 0 < 1-q^(r+2-j) := by
      rw [show r+2-j = (r+1-j)+1 by omega]; apply unit_gap
    apply (mul_le_mul_iff_left₀ hc).mp
    have iden : law (r+2) j * (1-q^(r+2-j)) =
        (1-q^(r+1)) * law r j * (1-q^(r+2)) := by
      rw [paper_kernel, ite_eq_left (by omega), paper_kernel, ite_eq_left h, hD, hE,
        ← mul_assoc (D j), ← div_div, div_mul_cancel₀ _ hc.ne']
      ring
    rw [iden]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) _)
      (mul_nonneg (unit_gap r).le (law_nonneg r j))
  · rw [paper_kernel r, ite_eq_right h, mul_zero]; exact law_nonneg _ _

#print axioms mass
#print axioms gain
end FourSelmer.Flip
