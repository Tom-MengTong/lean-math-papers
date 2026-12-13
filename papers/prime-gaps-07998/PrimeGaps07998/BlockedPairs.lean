import PrimeGaps07998.CellEnergy
import PrimeGaps07998.PairBill

/-! Cauchy over all long-variable indices and ratio bins, including empty
bins. The first weight disappears before using either derivative test. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset

def raw (X : ℝ) (W : ℤ → ℂ) (P : Pair → ℂ) (U : Finset Pair) (a b : ℤ) :=
  ∑ n ∈ Icc a b, W n * cell X P U n

def fiber (U : Finset Pair) (K R w : ℝ) (j : ℕ) :=
  U.filter (fun x => bin K R w x = j)

def grid (U : Finset Pair) (X K R w : ℝ) (P : Pair → ℂ) (i : ℕ × ℤ) :=
  cell X P (fiber U K R w i.1) i.2

variable {K R A X Γ w B D : ℝ} {U : Finset Pair} {a b : ℤ} {P : Pair → ℂ} {W : ℤ → ℂ}

theorem Box.reorder (h : Box U K R) (hw : 0 < w) (X : ℝ) (a b : ℤ)
    (W : ℤ → ℂ) (P : Pair → ℂ) :
    raw X W P U a b =
      ∑ i ∈ bins w ×ˢ Icc a b, W i.2 * grid U X K R w P i := by
  rw [sum_product,sum_comm,raw]
  refine sum_congr rfl ?_
  intro n _
  change W n * cell X P U n = ∑ j ∈ bins w, W n * cell X P (fiber U K R w j) n
  rw [← mul_sum]
  exact congrArg (W n * ·) (sum_fiberwise_of_maps_to
    (fun _ hx => h.bin_mem hw hx) (wave X P n)).symm

theorem Box.reassemble (h : Box U K R) (hw : 0 < w) (T : Pair → Pair → ℝ) :
    (∑ j ∈ bins w, ∑ x ∈ fiber U K R w j, ∑ y ∈ fiber U K R w j, T x y) =
    (∑ x ∈ U, ∑ y ∈ binSet U K R w x, T x y) := by
  rw [← sum_fiberwise_of_maps_to (fun _ hx => h.bin_mem hw hx)
    (fun x => ∑ y ∈ binSet U K R w x, T x y)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x hx => ?_
  have he : bin K R w x = j := (mem_filter.mp hx).2
  simp only [binSet,fiber,he]

theorem Box.energy (h : Box U K R) (hr : Row A a b) (hg : 0 < Γ)
    (hΓ : |X| = Γ*A*R^2) (hw : 0 < w) (hp : ∀ x ∈ U, ‖P x‖ ≤ B) :
    (∑ i ∈ bins w ×ˢ Icc a b, ‖grid U X K R w P i‖^2) ≤ B^2 * total K R A Γ w := by
  rw [sum_product]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.total_bound hr hg hΓ hw) (sq_nonneg B))
  rw [← h.reassemble hw (pairCost X a b),mul_sum]
  exact sum_le_sum fun j _ => cell_energy (V:=fiber U K R w j)
    (fun x hx => hp x (mem_filter.mp hx).1) X a b

theorem Row.grid_cost (hr : Row A a b) (hw : 0 < w) (hw' : w ≤ 1)
    (hW : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    (∑ i ∈ bins w ×ˢ Icc a b, ‖W i.2‖^2) ≤ (6*A/w)*D^2 := by
  refine (sum_le_sum (g:=fun _ => D^2) (fun i hi =>
    pow_le_pow_left₀ (norm_nonneg _) (hW _ (mem_product.mp hi).2) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul (bin_count hw hw') hr.card
    (by positivity) (by positivity)).trans_eq (by ring)

theorem Box.raw_bound (h : Box U K R) (hr : Row A a b) (hg : 0 < Γ)
    (hΓ : |X| = Γ*A*R^2) (hw : 0 < w) (hw' : w ≤ 1)
    (hp : ∀ x ∈ U, ‖P x‖ ≤ B) (hW : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    ‖raw X W P U a b‖^2 ≤ (6*A/w)*D^2*(B^2*total K R A Γ w) := by
  have ha := hr.pos
  rw [h.reorder hw]
  refine (norm_cauchy _ (fun i : ℕ × ℤ => W i.2) (grid U X K R w P)).trans ?_
  exact mul_le_mul (hr.grid_cost hw hw' hW) (h.energy hr hg hΓ hw hp)
    (by positivity) (by positivity)

end PrimeGaps.Ratios
