import QAbel
/-! Remove the linear phase by a one-step shift, retaining cancellation
inside the correction sum. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
variable {b θ r : ℝ} {n P : ℕ}

def step (b r : ℝ) (i : ℕ) := E (b*(2*(r+i)+1)) - 1

lemma step_var (j : ℕ) : ‖step b r (j+1) - step b r j‖ ≤ 16*|b| := by
  rw [step,step,sub_sub_sub_cancel_right]
  refine (E_dist _ _).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_one,show b*(2*(r+((j:ℝ)+1))+1)-b*(2*(r+j)+1) = 2*b by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

lemma step_end (hp : 0 < P) (hr : |r| ≤ 2*P) (hn : n ≤ 5*P) :
    ‖step b r n‖ ≤ 120*|b| *P := by
  have h : (n:ℝ) ≤ 5*P := by exact_mod_cast hn
  have h1 : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  have he : |2*(r+n)+1| ≤ 15*P := by
    obtain ⟨h2,h3⟩ := abs_le.mp hr
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine (E_max _).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_left he (abs_nonneg b)]

lemma step_exact (b θ r : ℝ) (n : ℕ) :
    pulse b θ r n * (E θ - 1) =
      (atom b θ r n - atom b θ r 0) -
        E θ * ∑ i ∈ range n, atom b θ r i * step b r i := by
  rw [eq_sub_iff_add_eq,pulse,sum_mul,mul_sum,←sum_add_distrib,←sum_range_sub (atom b θ r)]
  refine sum_congr rfl fun i _ => ?_
  have he : atom b θ r (i+1) = atom b θ r i * E θ * E (b*(2*(r+i)+1)) := by
    rw [atom,atom,←E_add,←E_add]; congr 1; push_cast; ring
  rw [he,step]
  ring

lemma step_bound {V : ℝ} (hp : 0 < P) (hr : |r| ≤ 2*P) (hn : n ≤ 5*P)
    (hv : ∀ j ≤ n, ‖pulse b θ r j‖ ≤ V) :
    ‖pulse b θ r n‖ * (4*|remZ θ|) ≤ 2 + 200*V*|b| *P := by
  have h := abel_cap (f:=atom b θ r) (g:=step b r) hv (step_end hp hr hn)
    (fun j _ => step_var j)
  refine (mul_le_mul_of_nonneg_left (E_min θ) (norm_nonneg _)).trans ?_
  rw [←norm_mul,step_exact]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le _ _).trans (by simp; norm_num)
  · rw [norm_mul,norm_E,one_mul]
    refine h.trans ?_
    have h0 := (norm_nonneg _).trans (hv n le_rfl)
    have hn' : (n:ℝ) ≤ 5*P := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ V*|b| by positivity)]

#print axioms step_bound
end
end FourSelmer.Arc
