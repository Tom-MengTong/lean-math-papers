import ShiftedBinom
open Finset
noncomputable section
namespace FourSelmer.Signs

def drift (h D : ℕ) : ℝ := (2*D+1)/(h:ℝ)
lemma prob_nonneg (n j : ℕ) : 0 ≤ prob n j := by unfold prob; positivity
lemma drift_nonneg (h D : ℕ) : 0 ≤ drift h D := by unfold drift; positivity

theorem adjacent {h D k : ℕ} (hh : 0 < h) (hd : D ≤ h)
    (lo : 2*h ≤ k+D) (hi : k ≤ 2*h+D) :
    |prob (4*h) k - prob (4*h) (k+1)| ≤ drift h D * prob (4*h) (k+1) := by
  have hv : (prob (4*h) (k+1))*((k:ℝ)+1) = prob (4*h) k * (4*(h:ℝ)-k) := by
    have he := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq (4*h) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : k ≤ 4*h)] at he
    push_cast at he
    unfold prob
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,he]
  have hb : |2*(k:ℝ)+1-4*h| ≤ 2*(D:ℝ)+1 := by
    have h₁ : 2*(h:ℝ) ≤ k+D := by exact_mod_cast lo
    have h₂ : (k:ℝ) ≤ 2*h+D := by exact_mod_cast hi
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : (4*(h:ℝ)-k)*(prob (4*h) k-prob (4*h) (k+1)) =
      (2*(k:ℝ)+1-4*h)*prob (4*h) (k+1) := by linarith
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hk : (h:ℝ) ≤ 4*h-k := by
    have : (k:ℝ) ≤ 3*h := by exact_mod_cast (show k ≤ 3*h by omega)
    linarith
  unfold drift
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  rw [←abs_of_nonneg (hp.le.trans hk),←abs_mul,he,abs_mul,abs_of_nonneg (prob_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right hb (prob_nonneg _ _)

#print axioms adjacent
end FourSelmer.Signs
