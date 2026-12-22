import NSPlane

/-! The alternating chain. The path space will be all sequences of
nonnegative integers. The kernel itself enforces support. -/
open Real Finset Filter Topology FourSelmer.Flip
noncomputable section
namespace FourSelmer.Walk

def K (r j : ℕ) := (law r j:ℝ)

lemma K_nonneg (r j : ℕ) : 0 ≤ K r j := by
  unfold K
  exact_mod_cast law_nonneg r j

lemma K_zero {r j : ℕ} (h : r < j) : K r j = 0 := by
  simp [K,paper_kernel, show ¬j ≤ r by omega]

lemma K_total (r : ℕ) : HasSum (K r) 1 := by
  have a : ∑ j ∈ range (r+1), K r j = 1 := by
    unfold K
    exact_mod_cast mass r (r+1) (Nat.lt_succ_self _)
  rw [←a]
  exact hasSum_sum_of_ne_finset_zero fun j hj => K_zero (by simp only [mem_range] at hj;omega)

lemma K_finite (r : ℕ) (S : Finset ℕ) : ∑ j ∈ S, K r j ≤ 1 :=
  ((K_total r).summable.sum_le_tsum _ (fun j _ => K_nonneg r j)).trans_eq (K_total r).tsum_eq

lemma K_le (r j : ℕ) : K r j ≤ 1 := by
  simpa using K_finite r {j}

lemma K_diag (r : ℕ) : K r r = ((2:ℝ)⁻¹)^r.choose 2 := by
  have d : 0 < (D r:ℝ) := by linarith [D_bounds.1 r]
  unfold K
  rw [paper_kernel,ite_eq_left (by simp),Nat.sub_self,Nat.zero_div,show E 0 = 1 by simp [E]]
  push_cast
  field_simp

lemma K_strict {r : ℕ} (hr : 2 ≤ r) : K r r < 1 := by
  rw [K_diag]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.choose_pos hr).ne'

abbrev Path := ℕ → ℕ
def tail (w : Path) : Path := fun i => w (i+1)
def cons (r : ℕ) (w : Path) : Path
  | 0 => r
  | i+1 => w i

@[simp] theorem head_cons (r : ℕ) (w : Path) : cons r w 0 = r := rfl
@[simp] theorem tail_cons (r : ℕ) (w : Path) : tail (cons r w) = w := rfl
@[simp] theorem cons_tail (w : Path) : cons (w 0) (tail w) = w := by
  funext i
  cases i <;> rfl

def headTail : (ℕ × Path) ≃ Path where
  toFun x := cons x.1 x.2
  invFun w := (w 0,tail w)
  left_inv _ := rfl
  right_inv := cons_tail

#print axioms K_total
#print axioms K_strict
end FourSelmer.Walk
