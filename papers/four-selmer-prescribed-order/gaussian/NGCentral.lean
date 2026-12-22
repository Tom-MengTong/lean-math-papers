import NGStirling
import BinomRatio

/-! Central binomial mass and the density at the mean. -/
open Real Stirling FourSelmer.Signs
noncomputable section
namespace FourSelmer.Gaussian

def density (h : ℕ) (x : ℝ) : ℝ :=
  (√(2*π*h))⁻¹ * exp (-((x-2*h)^2)/(2*h))

theorem density_pos {h : ℕ} (hh : 0 < h) (x : ℝ) : 0 < density h x := by
  unfold density
  positivity

lemma log_density {h : ℕ} (hh : 0 < h) (x : ℝ) :
    log (density h x) = -log (2*π*h)/2 - (x-2*h)^2/(2*h) := by
  unfold density
  rw [log_mul (by positivity) (by positivity),log_inv,log_sqrt (by positivity),log_exp]
  ring

lemma log_central {h : ℕ} (hh : 0 < h) :
    log (prob (4*h) (2*h)) - log (density h (2*h)) =
      (log (stirlingSeq (4*h))-log (√π)) -
        2*(log (stirlingSeq (2*h))-log (√π)) := by
  have he := Nat.choose_mul_factorial_mul_factorial (show 2*h ≤ 4*h by omega)
  rw [show 4*h-2*h=2*h by omega] at he
  have hp : 0 < ((4*h).choose (2*h):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2*h ≤ 4*h)
  rw [prob,log_div hp.ne' (by positivity),Real.log_pow,log_density hh,
    log_stirlingSeq_formula,log_stirlingSeq_formula,←he]
  push_cast
  rw [log_sqrt (by positivity),show (4:ℝ)=2*2 by norm_num]
  repeat' first | rw [log_div (by positivity) (by positivity)] |
    rw [log_mul (by positivity) (by positivity)]
  rw [log_exp]
  ring

lemma central {h : ℕ} (hh : 0 < h) :
    |log (prob (4*h) (2*h)) - log (density h (2*h))| ≤ 1/(h:ℝ) := by
  rw [log_central hh]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (log_stirling (n:=4*h) (by positivity))
    (mul_le_mul_of_nonneg_left (log_stirling (n:=2*h) (by positivity)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  push_cast
  field_simp
  norm_num

#print axioms central
end FourSelmer.Gaussian
