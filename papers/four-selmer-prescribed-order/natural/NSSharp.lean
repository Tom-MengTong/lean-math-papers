import NSProfile

/-! Two singleton events give a matching lower bound. Normalization
cannot remove the first-order error of the ratio of the two masses. -/
open Real Finset Filter Topology FourSelmer.Flip
noncomputable section
open scoped Classical
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

lemma first_ratio (m : ℕ) (h : 1 ≤ m) :
    predict m {1} = 2/3*(1-q^m)*predict m {0} := by
  have d : (D m:ℝ) = (D (m-1):ℝ)*(1-q^m) := by
    simpa only [Nat.sub_add_cancel h] using d_step (m-1)
  have d₀ : 0 < (D (m-1):ℝ) := by linarith [D_bounds.1 (m-1)]
  have y : 0 < 1-q^m := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have e : (E 1:ℝ) = 3/4 := by norm_num [E]
  rw [predict,predict,part_point h,part_point (Nat.zero_le _),←mul_div_assoc,
    weight,weight,Nat.sub_zero,d,e,show (E 0:ℝ)=1 by simp [E]]
  congr 1
  simp only [one_pow,ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,pow_zero,pow_one]
  generalize 1-q^m = z at y ⊢
  field_simp
  ring

lemma limit_ratio : limitLaw {1} = 2/3*limitLaw {0} := by
  rw [limitLaw,limitLaw,←mul_div_assoc,profile_point,profile_point]
  norm_num [profile,E]

lemma pred_zero (m : ℕ) : 1/32 ≤ predict m {0} := by
  have a : 1 ≤ weight m 0 := by simpa using (w_bounds m 0).1
  rw [predict,part_point (Nat.zero_le m)]
  exact (div_le_div_of_nonneg_left zero_le_one (normal_pos m) (norm_bounds m).2).trans
    (div_le_div_of_nonneg_right a (normal_pos m).le)

theorem lower_error {m : ℕ} (h : 1 ≤ m) {e : ℝ}
    (a : |predict m {0}-limitLaw {0}| ≤ e) (b : |predict m {1}-limitLaw {1}| ≤ e) :
    q^m/80 ≤ e := by
  have p := mul_le_mul_of_nonneg_left (pred_zero m) (show 0 ≤ q^m by positivity)
  linarith only [(abs_le.mp a).2,(abs_le.mp b).1,first_ratio m h,limit_ratio,p]

/-- Total variation of two probability laws given by their values on events. -/
def variation {α : Type} (P Q : Set α → ℝ) :=
  sSup (Set.range fun S => |P S-Q S|)

variable {α : Type} {P Q : Set α → ℝ} {e : ℝ}

lemma variation_le (b : ∀ S, |P S-Q S| ≤ e) : variation P Q ≤ e := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨S,rfl⟩
  exact b S

lemma event_le (b : ∀ S, |P S-Q S| ≤ e) (S : Set α) :
    |P S-Q S| ≤ variation P Q := by
  apply le_csSup _ (Set.mem_range_self S)
  refine ⟨e,?_⟩
  rintro _ ⟨T,rfl⟩
  exact b T

theorem sharp_prediction {m : ℕ} (hm : 1 ≤ m) :
    q^m/80 ≤ variation (predict m) limitLaw ∧ variation (predict m) limitLaw ≤ 128*q^m :=
  ⟨lower_error hm (event_le (not_far m) _) (event_le (not_far m) _),
    variation_le (not_far m)⟩

#print axioms sharp_prediction
end FourSelmer.Natural
