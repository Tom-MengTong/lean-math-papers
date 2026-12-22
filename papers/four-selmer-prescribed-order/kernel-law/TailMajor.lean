import OrderSlice
open Finset Filter Topology
noncomputable section
namespace FourSelmer.Flip
local notation "q" => ((2:ℝ)⁻¹)

lemma triangular_lower {N j : ℕ} (hn : 3 ≤ N) (h : N ≤ j) :
    N.choose 2 - N + j ≤ j.choose 2 := by
  have h₀ (n : ℕ) (h : 3 ≤ n) : n ≤ n.choose 2 := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n h ih => rw [Nat.choose_succ_succ n 1,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]; omega
  induction j, h using Nat.le_induction with
  | base => exact Nat.sub_add_cancel (h₀ _ hn) |>.le
  | succ n h ih => rw [Nat.choose_succ_succ n 1,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]; omega

def tailBase (N : ℕ) : ℝ := 16*q^(N.choose 2-N)

theorem tail_bound {N j : ℕ} (hn : 3 ≤ N) (h : N ≤ j) :
    16*q^j.choose 2 ≤ tailBase N*q^j := by
  unfold tailBase
  rw [mul_assoc, ←pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (triangular_lower hn h)) (by norm_num)

lemma major_mass (N : ℕ) (A δ : ℝ) :
    HasSum (fun j => (if j < N then A else 0) + 2*δ*mu j + tailBase N*q^j)
      (N*A + 2*δ + 2*tailBase N) := by
  have hc : HasSum (fun j : ℕ => if j < N then A else 0) (N*A) := by
    rw [show (N:ℝ)*A = ∑ j ∈ range N, (if j < N then A else 0) by
      rw [sum_congr rfl (g := fun _ => A) (fun j h => ite_eq_left (mem_range.mp h))]; simp]
    apply hasSum_sum_of_ne_finset_zero
    exact fun j hj => ite_eq_right (by simpa using hj)
  have hg := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ q) (by norm_num : q < 1)
  have hu := (hc.add (mu_mass.mul_left (2*δ))).add (hg.mul_left (tailBase N))
  norm_num at hu
  simpa [mul_comm (tailBase N) 2] using hu
end FourSelmer.Flip
