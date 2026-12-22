import NGCondition
import Mathlib.Analysis.Real.Pi.Bounds
import TwoErrors

/-! Removing a small exceptional mass of model labels. -/
open Real Finset FourSelmer.Signs FourSelmer.TestLaw FourSelmer.Sample
noncomputable section
namespace FourSelmer.Gaussian

def high (h y : ℕ) : Prop := log h ^ 2 < (y:ℝ)
instance (h y : ℕ) : Decidable (high h y) := by unfold high;infer_instance
def clip (h y : ℕ) := min y ⌊log h^2⌋₊

variable {I B : Type} [Fintype I] [Fintype B] {a : I → ℝ} {x : I → Row}
  {b : B → ℝ} {t : B → ℕ} {h m : ℕ} {ξ : ℝ}

def tailMass (h : ℕ) (b : B → ℝ) (t : B → ℕ) :=
  ∑ i, if high h (t i) then b i else 0

lemma clip_eq {y : ℕ} (e : ¬ high h y) : clip h y = y :=
  min_eq_left (Nat.le_floor (le_of_not_gt e))

lemma clip_short (H : Large h) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1)
    (ht : ∀ i, 1 ≤ t i) : Short h b (clip h ∘ t) := by
  refine ⟨hb,hs,fun i => le_min (ht i) (Nat.le_floor ?_),fun i => ?_⟩
  · simpa using H.l2
  · exact (Nat.cast_le.mpr (min_le_right (t i) ⌊log h^2⌋₊)).trans
      (Nat.floor_le (sq_nonneg _))

lemma clip_sum {G : Type} [NormedAddCommGroup G] (v : B → ℕ → G)
    (h : ℕ) (b : B → ℝ) (t : B → ℕ) (d : ℝ)
    (e : ∀ i j k, ‖v i j-v i k‖ ≤ b i*d) :
    ‖(∑ i, v i ((clip h ∘ t) i))- ∑ i, v i (t i)‖ ≤ tailMass h b t*d := by
  rw [←sum_sub_distrib,tailMass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  split
  · exact e _ _ _
  next a => simp [clip_eq a]

lemma norm_target (u : ℕ → ℕ → ℂ) (hu : ∀ r n, ‖u r n‖ ≤ 1) (h t : ℕ) :
    ‖target h t u‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun j _ => ?_) (pmass (4*h)).le)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (prob_nonneg _ _)]
  exact mul_le_of_le_one_right (prob_nonneg _ _) (model_norm _ _ (hu _))

lemma near_clip (hb : ∀ i, 0 ≤ b i) (hn : Near h a x b t ξ) :
    Near h a x b (clip h ∘ t) (ξ+tailMass h b t*2) := by
  intro u hu
  have d := clip_sum (fun i y => (b i:ℂ)*target h y u) h b t 2 (by
    intro i j k
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb i)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      ((add_le_add (norm_target u hu h j) (norm_target u hu h k)).trans_eq (by norm_num))) (hb i))
  rw [norm_sub_rev] at d
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hn u hu) d)

lemma density_le (H : Large h) (x : ℝ) : density h x ≤ 1 := by
  have hh : (1:ℝ) ≤ h := by exact_mod_cast H.pos
  have e : 1 ≤ √(2*π*h) := le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have t := H.hp
  exact (mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ e)).trans
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

lemma clip_density (H : Large h) (hb : ∀ i, 0 ≤ b i) (m : ℕ) (t : B → ℕ) :
    |shiftedMain h m b (clip h ∘ t)-shiftedMain h m b t| ≤ tailMass h b t := by
  have d := clip_sum (fun i y => b i*density h ((2*m+y-1:ℕ):ℝ)) h b t 1 (by
    intro i j k
    rw [←mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hb i),Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (hb i)
    · linarith [density_pos H.pos ((2*m+j-1:ℕ):ℝ),density_le H ((2*m+k-1:ℕ):ℝ)]
    · linarith [density_pos H.pos ((2*m+k-1:ℕ):ℝ),density_le H ((2*m+j-1:ℕ):ℝ)])
  rwa [mul_one,Real.norm_eq_abs] at d

#print axioms near_clip
#print axioms clip_density
end FourSelmer.Gaussian
