import BinomRatio
open Finset
noncomputable section
namespace FourSelmer.Signs

theorem shift_bound {h D z N : ℕ} (hh : 0 < h) (hd : D ≤ h)
    (lo : 2*h+N ≤ z+D) (hi : z ≤ 2*h+D) (hn : N ≤ z)
    (he : 2*N*drift h D ≤ 1) (j : ℕ) (hj : j ≤ N) :
    |prob (4*h) (z-j) - prob (4*h) z| ≤ 2*j*drift h D * prob (4*h) z := by
  have hp := prob_nonneg (4*h) z
  have ha := drift_nonneg h D
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (by omega)
    have hu : 2*j*drift h D ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by gcongr; omega) ha) he
    have hb : prob (4*h) (z-j) ≤ 2*prob (4*h) z := by
      linarith [(abs_le.mp ih').2,mul_le_mul_of_nonneg_right hu hp]
    have ht := adjacent (k:=z-(j+1)) hh hd (by omega) (by omega)
    rw [show z-(j+1)+1 = z-j by omega] at ht
    apply (abs_sub_le _ (prob (4*h) (z-j)) _).trans
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb ha]

def anchor {B : Type} [Fintype B] (h m : ℕ) (b : B → ℝ) (t : B → ℕ) :=
  ∑ i, b i * prob (4*h) (2*m+t i-1)

theorem local_window {B : Type} [Fintype B] {h m N D : ℕ} {b : B → ℝ} {t : B → ℕ}
    (hb : ∀ i, 0 ≤ b i) (ht : ∀ i, 1 ≤ t i)
    (hh : 0 < h) (hd : D ≤ h) (_hm : N ≤ 2*m)
    (lo : 2*h+N ≤ 2*m+D) (hi : ∀ i, 2*m+t i-1 ≤ 2*h+D)
    (he : 2*N*drift h D ≤ 1) (j : ℕ) (hj : j ≤ N) :
    |(∑ i, b i * prob (4*h) (2*m-j+t i-1)) - anchor h m b t| ≤
    2*j*drift h D * anchor h m b t := by
  unfold anchor
  rw [←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have := ht i
  rw [←mul_sub,abs_mul,abs_of_nonneg (hb i),mul_left_comm,
    show 2*m-j+t i-1 = 2*m+t i-1-j by omega]
  exact mul_le_mul_of_nonneg_left (shift_bound hh hd (by omega) (hi i) (by omega) he j hj) (hb i)
#print axioms local_window
end FourSelmer.Signs
