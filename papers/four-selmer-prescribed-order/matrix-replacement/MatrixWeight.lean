import MatrixReadout
/-! Average the discrepancy before taking absolute values in p.
No p,d-dependent joint weight is allowed. -/
open Finset FourSelmer.Replace FourSelmer.Fibers FourSelmer.Sample
noncomputable section
namespace FourSelmer.Chart
variable {P Q : Finset ℕ} {G : List ℕ → Finset ℕ} {n : ℕ} {D : Data n}
  {t : ℕ → ℕ} {x : ℕ → ℕ → Row} {o : ℕ} {l k : ℤ}
  {u : Test} {c : ℕ → ℂ}

theorem retained (hm : Matches P Q G D t x o l k) (hu : bounded u)
    (hc : ∀ i ∈ P, ‖c i‖ ≤ 1) {m : List ℕ} (h : m ∈ tuples n Q) :
    ‖∑ p ∈ P, c p * reference t x o l k u p (twist m)‖ ≤
      ‖Replace.discrepancy G c (readout t D u) (actual D) m‖ + cost P G D m := by
  let f (p : ℕ) := c p * reference t x o l k u p (twist m)
  have he : (∑ p ∈ G m, f p) = Replace.discrepancy G c (readout t D u) (actual D) m +
      ∑ p ∈ G m, c p * (mean (readout t D u m p) -
        Signs.test (t p) (u (t p)) (Signs.scoreAt l k (twist m) (o+p))) := by
    unfold Replace.discrepancy
    rw [←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [←mul_add,sub_add_sub_cancel]
    exact congrArg (c p * ·) (congrArg (· - _) ((D m p).exact_probe (hm.read m h p hp) u (t p)).symm)
  have he' : (∑ p ∈ P, f p) = (∑ p ∈ P \ G m, f p) + (∑ p ∈ G m, f p) :=
    (sum_sdiff (hm.subset m h)).symm
  have hb : ‖∑ p ∈ P \ G m, f p‖ ≤ 2*((P \ G m).card : ℝ) := by
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _ ∈ P \ G m, (2:ℝ))
    · refine sum_le_sum fun p hp => ?_
      unfold f
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hc _ (mem_sdiff.mp hp).1)).trans
      unfold reference Signs.test
      exact (norm_sub_le _ _).trans ((add_le_add (hu _ _ _) (TestLaw.model_norm _ _ (hu _ _))).trans
        (by norm_num))
    · simp [mul_comm]
  change ‖∑ p ∈ P, f p‖ ≤ _
  rw [he',he,cost]
  refine (norm_add_le _ _).trans ((add_le_add hb (norm_add_le _ _)).trans ?_)
  rw [add_left_comm]
  apply add_le_add le_rfl
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc _ (hm.subset m h hp))).trans
    ((D m p).to_score (hm.score m h p hp) hu)

theorem ordered_to_twists {Z : ℕ} (hq : Pool Z Q)
    {f : ℕ → ℕ → ℂ} {A : ℝ}
    (hb : ∀ c : ℕ → ℂ, (∀ i ∈ P, ‖c i‖ ≤ 1) →
      (∑ m ∈ tuples n Q, ‖∑ p ∈ P, c p * f p (twist m)‖) ≤ count n Q * A) :
    weighted P (twists n Q) f (((twists n Q).card:ℝ) * A) := by
  suffices h : weighted (twists n Q) P (fun d p => f p d) (((twists n Q).card:ℝ) * A) from h.flip
  intro w c hw hc
  have he := hb c hc
  rw [twist_sum hq n (fun d => ‖∑ p ∈ P, c p * f p d‖),twist_card hq,mul_assoc] at he
  have hh := le_of_mul_le_mul_left he (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hh)
  intro d hd
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw _ hd)

def labeledGap (P D : Finset ℕ) (o : ℕ) (l k : ℤ) (t : ℕ → ℕ)
    (x : ℕ → ℕ → Row) (C : ℝ) :=
  ∀ u : Test, bounded u → weighted P D (reference t x o l k u) C

lemma labeledGap.actual {T : Finset ℕ} {C : ℝ} (h : labeledGap P T o l k t x C) :
    actualGap P T o l k t x C := fun u hu => h (fun _ => u) (fun _ => hu)

#print axioms retained
#print axioms ordered_to_twists
#print axioms labeledGap.actual
end FourSelmer.Chart
