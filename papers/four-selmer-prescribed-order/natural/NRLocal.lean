import NRBlend

/-! Uniformity across the finite set of local classes. -/
open Finset Filter Real Topology FourSelmer.Sieve FourSelmer.Walk FourSelmer.Natural
noncomputable section
namespace FourSelmer.Change

def Conditional (B : ℕ) (b : Parity) (f : Signed → Path) (c : ℝ) :=
  ∀ i ∈ cells B, OnCell (cluster B i) (f ∘ row i) (b i).toNat c

def Descending (f : Signed → Path) :=
  ∀ s : Signed, 0 < s.2 → Antitone (f s)

def cost (B : ℕ) : ℝ := (↑(4*B:ℕ):ℝ)+1

lemma cost_pos (B : ℕ) : 0 < cost B := by unfold cost; positivity

variable {B H : ℕ} {b : Parity} {f : Signed → Path} {c : ℝ}
abbrev pool (B H : ℕ) (i : Index) := cluster B i (H/a i)

theorem uniform_cells (d : Descending f) (h : Conditional B b f c) (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ cells B, ∀ U,
    |Walk.count (pool B H i) (f ∘ row i) U - (pool B H i).card * response b i U| ≤
      (pool B H i).card * speed (c/2) H := by
  refine (eventually_all_finset (cells B)).2 fun i t => ?_
  have D : ∀ Y, ∀ n ∈ cluster B i Y, Antitone ((f ∘ row i) n) := by
    intro _ n hn
    exact d _ (mul_pos (row_pos t) (cluster_mem.mp hn).1.1)
  filter_upwards [ready hc,tends.eventually (eventually_ge_atTop B),
    (Nat.tendsto_div_const_atTop (row_pos t).ne').eventually (on_cell (h i t) D)]
    with H R top localBound U
  exact (localBound U).trans (mul_le_mul_of_nonneg_left
    (R.lift _ (root_div (row_pos t) ((old_bound t).trans top))) (Nat.cast_nonneg _))

lemma adjust (L : Level B) (b : Parity) {i : Index} (t : i ∈ cells B)
    (f : Signed → Path) (H : ℕ) (U : Set Path) (v : ℝ)
    (e : |Walk.count (pool B H i) (f ∘ row i) U - (pool B H i).card*response b i U|
      ≤ (pool B H i).card*v) :
    |Walk.count (pool B H i) (f ∘ row i) U - (pool B H i).card*blend (ratio B b) U -
      coefficient B H * H*(Sieve.weight B i*(response b i U-blend (ratio B b) U))|
      ≤ (pool B H i).card*v + cost B * √(H:ℝ) := by
  have aux := mul_le_mul (cell_weight L t H) (discrepancy L b i U)
    (abs_nonneg _) (by positivity)
  rw [←abs_mul,mul_one] at aux
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add e aux))
  unfold pool
  congr 1
  ring

#print axioms uniform_cells
#print axioms adjust
end FourSelmer.Change
