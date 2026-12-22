import NRLocal

/-! The empirical squarefree law has the same parity mixture at all
heights up to the error of the local theorem, with a loss in c. -/
open Finset Filter Real Topology FourSelmer.Sieve FourSelmer.Walk FourSelmer.Natural
noncomputable section
namespace FourSelmer.Change

def loss (B : ℕ) : ℝ := 1 + 2*(cells B).card*cost B

lemma loss_pos (B : ℕ) : 0 < loss B := by
  have := cost_pos B
  unfold loss
  positivity

lemma normalize {x y s z : ℝ} (p : 0 < s) (h : |x-s*y| ≤ s*z) :
    |x/s-y| ≤ z := by
  rw [div_sub' p.ne',abs_div,abs_of_pos p]
  exact (div_le_iff₀ p).2 (by rw [mul_comm z];exact h)

variable {B H : ℕ} {b : Parity} {f : Signed → Path} {c : ℝ}

theorem free_bound (L : Level B) (v : ℝ) (U : Set Path)
    (e : ∀ i ∈ cells B, |Walk.count (pool B H i) (f ∘ row i) U -
      (pool B H i).card * response b i U| ≤ (pool B H i).card * v) :
    |Walk.count (sfBox H) f U - (sfBox H).card*blend (ratio B b) U| ≤
      (sfBox H).card * v + (cells B).card * (cost B * √(H:ℝ)) := by
  have g := Finset.sum_le_sum fun i t => adjust L b t f H U v (e i t)
  have q := (Finset.abs_sum_le_sum_abs _ _).trans g
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    centered L b U,mul_zero,sub_zero,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul,←Finset.sum_mul] at q
  rw [test_cells L,card_cells L]
  exact q

lemma income (R : Ready c H) (B : ℕ) :
    (sfBox H).card * speed (c/2) H + (cells B).card * (cost B * √(H:ℝ)) ≤
      (sfBox H).card * (loss B * speed (c/2) H) := by
  have w : 0 ≤ speed (c/2) H := (exp_pos _).le
  have p := R.root.trans (mul_le_mul_of_nonneg_right
    (by linarith [(size_sf H).1] : (H:ℝ) ≤ 2*(sfBox H).card) w)
  have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p (cost_pos B).le)
    (Nat.cast_nonneg (cells B).card)
  unfold loss
  linarith only [z]

theorem squarefree (L : Level B) (d : Descending f) (h : Conditional B b f c)
    (hc : 0 < c) : Near (sample sfBox f) (blend (ratio B b)) (loss B) (c/2) := by
  filter_upwards [ready hc,uniform_cells d h hc] with H R e U
  have p : 0 < (H:ℝ) := by exact_mod_cast R.hp
  exact normalize ((half_pos p).trans_le (size_sf H).1)
    ((free_bound L _ _ (fun i t => e i t U)).trans (income R B))

#print axioms free_bound
#print axioms squarefree
end FourSelmer.Change
