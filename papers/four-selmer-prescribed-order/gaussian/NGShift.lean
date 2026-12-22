import NGBand
open Real Filter FourSelmer.Signs
noncomputable section
namespace FourSelmer.Gaussian

variable {h : ℕ} {A x z : ℝ}

lemma widen (H : Large h) (hx : |x-2*h| ≤ A*radius h)
    (hz : |z-x| ≤ log h^2) : |z-2*h| ≤ (A+1)*radius h := by
  rw [show z-2*h = (z-x)+(x-2*h) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hz.trans H.wide) hx).trans_eq (by ring))

lemma move_log (H : Large h) (hx : |x-2*h| ≤ A*radius h)
    (hz : |z-x| ≤ log h^2) :
    |log (density h z)-log (density h x)| ≤ (A+1)*rate h := by
  have hp := H.hp
  have pr := H.rp
  rw [log_density H.pos,log_density H.pos,
    show -log (2*π*h)/2 - (z-2*h)^2/(2*h) - (-log (2*π*h)/2 - (x-2*h)^2/(2*h)) =
      -((z-x)*((z-2*h)+(x-2*h))/(2*h)) by ring,abs_neg,abs_div,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2*h)]
  have a : |(z-2*h)+(x-2*h)| ≤ 2*((A+1)*radius h) :=
    (abs_add_le _ _).trans ((add_le_add (widen H hx hz) hx).trans (by linarith))
  refine (div_le_div_of_nonneg_right (mul_le_mul hz a (abs_nonneg _) (sq_nonneg _))
    (by positivity : (0:ℝ) ≤ 2*h)).trans_eq ?_
  rw [rate,scale]
  ring

theorem move (H : Large h) (hx : |x-2*h| ≤ A*radius h)
    (hz : |z-x| ≤ log h^2) (hc : 2*((A+1)*rate h) ≤ 1) :
    |density h z - density h x| ≤ 2*((A+1)*rate h)*density h x ∧
      density h z ≤ 2*density h x := by
  have e := abs_ratio (density_pos H.pos _) (density_pos H.pos _)
    (by linarith : (A+1)*rate h ≤ 1) (move_log H hx hz)
  exact ⟨e,by linarith [(abs_le.mp e).2,
    mul_le_mul_of_nonneg_right hc (density_pos H.pos x).le]⟩

#print axioms move
end FourSelmer.Gaussian
