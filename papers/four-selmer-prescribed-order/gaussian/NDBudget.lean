import NDLocal

/-! Reserve three powers of h for simultaneous fixed-side tests.
The label sum has just two output coordinates after marginalization. -/
open Finset Real FourSelmer.Fibers
noncomputable section
namespace FourSelmer.Gaussian

def allowance (A : ℝ) (n : ℕ) := goal A + n + 3
def box (h k : ℕ) (p d : ℝ) := saving h k * (p*d)

variable {h n : ℕ} {A C p d : ℝ}

lemma support_cost (hh : 40 ≤ h) : (((4*h+2:ℕ)^2:ℕ)+1:ℝ) ≤ (h:ℝ)^3 := by
  have a : (40:ℝ) ≤ h := by exact_mod_cast hh
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg (h:ℝ))]

lemma box_le (hh : 0 < h) (hp : 0 ≤ p) (hd : 0 ≤ d) (hr : goal A ≤ n) :
    box h n p d ≤ saving h (goal A) * (p*d) :=
  mul_le_mul_of_nonneg_right (saving_down hh hr) (mul_nonneg hp hd)

lemma box_swap (h n : ℕ) (p d : ℝ) : box h n p d = box h n d p := by
  unfold box;rw [mul_comm p]

lemma box_exact (hh : 0 < h) (p d : ℝ) (A : ℝ) (n : ℕ) :
    (h:ℝ)^3 * box h (allowance A n) p d =
      saving h n*p*(saving h (goal A)*d) := by
  rw [box,allowance,←mul_assoc,mul_comm _ (saving _ _),saving_shift hh,saving_mul]
  ring

lemma budget (hh : 40 ≤ h) (_hp : 0 ≤ p) (hd : 0 < d) (hc : 0 ≤ C)
    (hu : C ≤ box h (allowance A n) p d) {b : ℝ}
    (hb : b * (saving h (goal A)*d) ≤ (((4*h+2:ℕ)^2:ℕ)+1:ℝ)*C) :
    b ≤ saving h n*p := by
  have q : 0 < h := by omega
  apply le_of_mul_le_mul_right _ (mul_pos (saving_pos q (goal A)) hd)
  rw [←box_exact q]
  exact hb.trans (mul_le_mul (support_cost hh) hu hc (by positivity))

lemma cut_box {a u : ℕ} {P D : ℝ} (hh : 0 < h)
    (hp : P ≤ (h:ℝ)^a * p) (hd : D ≤ (h:ℝ)^u * d)
    (hs : 0 ≤ p) (ht : 0 ≤ D) :
    box h (n+(a+u)) P D ≤ box h n p d := by
  unfold box
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hp hd ht (by positivity))
    (saving_pos hh _).le).trans_eq ?_
  rw [show (h:ℝ)^a*p*(h^u*d)=(h:ℝ)^(a+u)*(p*d) by rw [pow_add];ring,
    ←mul_assoc,saving_shift hh]

#print axioms budget
#print axioms cut_box
end FourSelmer.Gaussian
