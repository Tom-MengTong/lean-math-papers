import AltLaw

/-! Section 8, equation (kernel). All probabilities below are rationals. -/
open Matrix Module TauCeti Finset
noncomputable section
namespace FourSelmer.Flip

def D (m : ℕ) : ℚ := ∏ i ∈ range m, (1 - (2:ℚ)⁻¹ ^ (i+1))
def E (m : ℕ) : ℚ := ∏ i ∈ range m, (1 - ((2:ℚ)⁻¹ ^ 2) ^ (i+1))
def G (m : ℕ) : ℚ := ∏ i ∈ range m, ((2:ℚ) ^ (i+1) - 1)

lemma G_eq (m : ℕ) : G m = (2:ℚ) ^ (m+1).choose 2 * D m := by
  unfold G D
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ, ih, Nat.choose_succ_succ (m+1), Nat.choose_one_right,
        pow_add, inv_pow]
    field_simp
    ring

lemma sym_prod {r j : ℕ} (h : j ≤ r) :
    symmetricKernelLaw F r j = D r / (E ((r-j)/2) * G j) := by
  have hc : (Nat.card F : ℚ) = 2 := by
    rw [Nat.card_eq_fintype_card,ZMod.card]; norm_num
  rw [symmetricKernelLaw_eq_prod F h,hc]
  rfl

lemma scale_law {r j : ℕ} (h : j ≤ r) (he : j%2 = r%2) :
    law r j = (2:ℚ)^j * symmetricKernelLaw F r j := by
  cases j with
  | zero => rw [law_zero he.symm, pow_zero,one_mul]
  | succ j =>
    have hd : (r-j)/2 = (r-(j+1))/2 := by omega
    have hg : G (j+1) = G j * ((2:ℚ)^(j+1)-1) := prod_range_succ _ _
    have hn : (2:ℚ)^(j+1)-1 ≠ 0 :=
      (sub_pos.mpr (one_lt_pow₀ (by norm_num : (1:ℚ) < 2) j.succ_ne_zero)).ne'
    rw [law_succ he, sym_prod h, sym_prod (by omega : j ≤ r), hd, hg, ← mul_assoc, ← div_div]
    generalize D r / (E ((r-(j+1))/2)*G j) = x
    field_simp
    ring

/-- Exact law of the nullity of a uniformly sampled alternating matrix over F₂. -/
theorem paper_kernel (r j : ℕ) : law r j =
    if j ≤ r ∧ j%2 = r%2 then
      (2:ℚ)⁻¹ ^ j.choose 2 * D r / (D j * E ((r-j)/2))
    else 0 := by
  split
  · rename_i h
    rw [scale_law h.1 h.2,sym_prod h.1,G_eq, Nat.choose_succ_succ j 1,
      Nat.choose_one_right, pow_add, inv_pow]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    have hh : (2:ℚ)^j ≠ 0 := by positivity
    field_simp
  · rename_i h
    by_cases he : j%2 = r%2
    · have : IsEmpty {A : Al r // nul A.val = j} := by
        refine ⟨fun ⟨A,hA⟩ => h ⟨?_,he⟩⟩
        rw [← hA]
        exact A.val.finrank_ker_mulVecLin_le_card.trans_eq (Fintype.card_fin r)
      simp [law]
    · exact law_wrong he

#print axioms paper_kernel
end FourSelmer.Flip
