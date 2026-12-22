import NGCentral
import NGOne

/-! The local Gaussian approximation with explicit logarithmic error. -/
open Real FourSelmer.Signs
noncomputable section
namespace FourSelmer.Gaussian

def deviation (h : ℕ) (k : ℕ) : ℝ :=
  log (prob (4*h) k) - log (density h k)

lemma prob_pos {n k : ℕ} (hk : k ≤ n) : 0 < prob n k := by
  have := Nat.choose_pos hk
  unfold prob
  positivity

lemma dev_step {h j : ℕ} (hj : j < h) :
    |deviation h (2*h+j+1)-deviation h (2*h+j)| ≤
      ((j:ℝ)+1)/h^2 + ((j:ℝ)+1)^3/h^3 := by
  have hk : 2*h+j+1 ≤ 4*h := by omega
  have hh : 0 < h := by omega
  have he := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq (4*h) (2*h+j))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 2*h+j ≤ 4*h)] at he
  have d : prob (4*h) (2*h+j+1)*(2*h+j+1:ℝ) = prob (4*h) (2*h+j)*(2*h-j:ℝ) := by
    norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
    unfold prob
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,he]
    ring
  have i : (j:ℝ)+1 ≤ h := by exact_mod_cast hj
  have s := congrArg log d
  rw [log_mul (prob_pos hk).ne' (by positivity),
    log_mul (prob_pos (Nat.le_of_succ_le hk)).ne' (by linarith)] at s
  rw [deviation,deviation,log_density hh,log_density hh]
  push_cast
  refine (congrArg abs ?_).le.trans (bernoulli_step (by positivity) (by positivity) i)
  rw [show log (prob (4*h) (2*h+j+1)) =
    log (prob (4*h) (2*h+j))+log (2*h-j:ℝ)-log (2*h+j+1:ℝ) by linarith only [s]]
  ring

lemma dev_bound {h j : ℕ} (hh : 0 < h) (hj : j ≤ h) :
    |deviation h (2*h+j)| ≤ 1/(h:ℝ) + (j:ℝ)^2/h^2 + (j:ℝ)^4/h^3 := by
  induction j with
  | zero =>
    simpa [deviation] using central hh
  | succ j ih =>
    have d := dev_step (h:=h) (j:=j) hj
    have z := ih (by omega)
    have u := (abs_add_le _ _).trans (add_le_add z d)
    rw [add_sub_cancel] at u
    refine u.trans ?_
    push_cast
    have h₂ : (j:ℝ)^2/h^2 + ((j:ℝ)+1)/h^2 ≤ (j+1:ℝ)^2/h^2 := by
      rw [←add_div]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) j]) (by positivity)
    have h₄ : (j:ℝ)^4/h^3 + ((j:ℝ)+1)^3/h^3 ≤ (j+1:ℝ)^4/h^3 := by
      rw [←add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) j) 3, sq_nonneg (j:ℝ), Nat.cast_nonneg (α:=ℝ) j]
    linarith only [h₂,h₄]

#print axioms dev_bound
end FourSelmer.Gaussian
