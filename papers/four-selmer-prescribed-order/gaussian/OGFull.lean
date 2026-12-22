import OGScore

/-! An estimate uniform over the distribution of the labels. -/
open Finset Filter Real FourSelmer.Flip FourSelmer.Sample FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.Central

variable {I B : Type} [Fintype I] [Fintype B] {a : I → ℝ} {x : I → Row}
  {b : B → ℝ} {t : B → ℕ} {h n : ℕ}

def Good (h n : ℕ) := ∀ t : ℕ, 1 ≤ t → ¬high h t → |expect h t-rho/2| ≤ 10*saving h n

lemma mixture (hh : 0 < h) (G : Good h n) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i=1)
    (ht : ∀ i, 1 ≤ t i) (he : tailMass h b t ≤ saving h n) :
    |(∑ i, b i * expect h (t i)) - rho/2| ≤ 12*saving h n := by
  have z := saving_pos hh n
  have d (i : B) :
      |b i * expect h (t i)-b i * (rho/2)| ≤ b i * (10*saving h n) +
        (if high h (t i) then b i else 0)*2 := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (hb i)]
    split
    next u =>
      have r := expect_bounds h (t i)
      have s : |expect h (t i)-rho/2| ≤ 2 :=
        abs_le.mpr ⟨by linarith [r.1,rho_est.2],by linarith [r.2,rho_est.1]⟩
      exact le_add_of_nonneg_of_le (mul_nonneg (hb i) (by positivity))
        (mul_le_mul_of_nonneg_left s (hb i))
    next u =>
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (G _ (ht i) u) (hb i)
  have e := (abs_sum_le_sum_abs _ (univ : Finset B)).trans (sum_le_sum fun i _ => d i)
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul,hs,one_mul,one_mul] at e
  unfold tailMass at he
  linarith only [e,he]

theorem big_sha (hh : 0 < h) (G : Good h n) (hv : ∀ i, (x i).valid)
    (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i=1) (ht : ∀ i, 1 ≤ t i)
    (H : Near h a x b t (saving h n)) (he : tailMass h b t ≤ saving h n) :
    |population h a x - rho/2| ≤ 13*saving h n := by
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (score_transfer hv H) (mixture hh G hb hs ht he)).trans_eq (by ring))

#print axioms big_sha
end FourSelmer.Central
