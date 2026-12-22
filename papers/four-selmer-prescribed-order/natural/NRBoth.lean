import NRStretch

/-! Adding all square multiples preserves the limiting law. -/
open Finset Filter Real Topology FourSelmer.Sieve FourSelmer.Walk FourSelmer.Natural
noncomputable section
namespace FourSelmer.Change

variable {B H : ℕ} {C c : ℝ} {f : Signed → Path} {Q : Set Path → ℝ}

theorem integers (v : ∀ U, Q U ∈ Set.Icc (0:ℝ) 1)
    (h : Near (sample sfBox f) Q C c) (w : Sieve.Invariant f)
    (hC : 0 ≤ C) (hc : 0 < c) :
    Near (sample signedBox f) Q (C+2) (c/2) := by
  filter_upwards [ready hc,pieces v h hC hc] with H R k U
  have p : 0 < (H:ℝ) := by exact_mod_cast R.hp
  have s : ((signedBox H).card:ℝ) = 2*H := by rw [signed_card];push_cast;rfl
  have z := Finset.sum_le_sum fun u t => k u t U
  have y := (Finset.abs_sum_le_sum_abs _ _).trans z
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_add_distrib,
    ←Finset.sum_mul,←Finset.mul_sum,←size_all,←test_all H w U] at y
  apply normalize (by rw [s];positivity : 0 < ((signedBox H).card:ℝ))
  refine y.trans ?_
  rw [s]
  have T := mul_le_mul_of_nonneg_left (tail_cost R) (by positivity : (0:ℝ) ≤ 2*H)
  linarith only [T]

lemma relax {P : Laws} (h : Near P Q C c)
    (hC : 0 ≤ C) (hc : 0 < c) : Near P Q (C+2) (c/2) := by
  filter_upwards [h] with H v U
  refine (v U).trans (mul_le_mul (by linarith) ?_ (exp_pos _).le (by linarith))
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)))

variable {b : Parity} {g : ℤ → Path}

theorem both (L : Level B) (d : ∀ k, k ≠ 0 → Antitone (g k))
    (w : TwistInvariant g) (h : Conditional B b (g ∘ value) c) (hc : 0 < c)
    (sf : Bool) :
    Near (sample (points sf) g) (blend (ratio B b)) (loss B+2) (c/2/2) := by
  have down : Descending (g ∘ value) :=
    fun _ e => d _ (Int.natAbs_pos.mp (by rwa [value_abs]))
  have A := squarefree L down h hc
  rw [integer_sample]
  cases sf
  · exact integers (blend_bounds L b) A (invariant_signed w) (loss_pos B).le (half_pos hc)
  exact relax A (loss_pos B).le (half_pos hc)

#print axioms integers
#print axioms both
end FourSelmer.Change
