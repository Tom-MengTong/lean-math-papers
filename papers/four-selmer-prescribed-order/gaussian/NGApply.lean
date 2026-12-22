import NGClip

/-! Given a comparison against the binomial model and an exceptional label
bound, all order and conditional estimates hold on the same central window. -/
open Real Filter FourSelmer.Signs FourSelmer.Sample
noncomputable section
namespace FourSelmer.Gaussian

lemma rate_formula {h : ℕ} (hh : 0 < h) :
    rate h = log h ^ (5/2:ℝ) / √h := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have hl := Real.log_natCast_nonneg h
  rw [rate,scale,radius,sqrt_mul hp.le,
    show (5/2:ℝ) = (2:ℕ)+1/2 by norm_num,rpow_add_of_nonneg hl (by norm_num) (by norm_num),
    rpow_natCast,←sqrt_eq_rpow]
  field_simp
  rw [sq_sqrt hp.le]
  ring

lemma scale_formula {h : ℕ} (hh : 0 < h) : scale h = √(log h) / √h := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  rw [scale,radius,sqrt_mul hp.le]
  field_simp
  rw [sq_sqrt hp.le]
  ring

variable {I B : Type} [Fintype I] [Fintype B] {a : I → ℝ} {x : I → Row}
  {b : B → ℝ} {t : B → ℕ} {A ξ : ℝ} {h : ℕ}

/-- The finite version holds for every h passing the numerical tests in
Accurate. The theorem accurate supplies these tests eventually. -/
theorem condition (H : Accurate A h) (hv : ∀ i, (x i).valid)
    (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1) (ht : ∀ i, 1 ≤ t i)
    (hn : Near h a x b t ξ) (he : ξ ≤ saving h (goal A))
    (htail : tailMass h b t ≤ saving h (goal A)) :
    ∀ m, centralOrder A h m → Result A h m a x (shiftedMain h m b t) := by
  intro m hx
  exact condition_short H hx (clip_short H.toLarge hb hs ht)
    ((clip_density H.toLarge hb m t).trans htail) hv (near_clip hb hn)
    (by linarith only [he,htail])

#print axioms rate_formula
#print axioms scale_formula
#print axioms condition
end FourSelmer.Gaussian
