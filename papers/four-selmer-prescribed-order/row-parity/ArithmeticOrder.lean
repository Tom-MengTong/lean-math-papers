import GroupEvent
open FourSelmer.Flip FourSelmer.TestLaw
noncomputable section
open scoped Classical
namespace FourSelmer.Sample

variable {A B : Type} [Fintype A] [Fintype B]
def hist (m : ℕ) (a : A → ℝ) (x : A → Row) (j : ℕ) :=
  ∑ i, if (x i).order = 4^(m+1) ∧ (x i).j=j then a i else 0

def rankMass (m : ℕ) (a : A → ℝ) (x : A → Row) :=
  ∑ i, if (x i).event m then a i else 0

lemma hist_eq (m : ℕ) (a : A → ℝ) (x : A → Row) (hx : ∀ i, (x i).valid) :
    hist m a x = observed m a (fun i => (x i).r) (fun i => (x i).j) := by
  funext j
  unfold hist observed
  apply Finset.sum_congr rfl
  intro i _
  simp only [(x i).order_iff (hx i)]
  by_cases he : (x i).j = j
  · simp [he]
  · simp [he]

lemma mass_at_zero (m : ℕ) (a : A → ℝ) (x : A → Row) (hx : ∀ i, (x i).valid) :
    hist m a x 0 = rankMass m a x := by
  rw [hist_eq m a x hx]
  unfold observed rankMass
  apply Finset.sum_congr rfl
  intro i _
  simp only [(x i).event_iff (hx i)]

lemma hist_sum (m : ℕ) (a : A → ℝ) (x : A → Row) :
    ∑' j, hist m a x j = ∑ i, if (x i).order = 4^(m+1) then a i else 0 := by
  apply HasSum.tsum_eq
  apply hasSum_sum
  intro i _
  by_cases h : (x i).order = 4^(m+1)
  · simpa [h,eq_comm] using (hasSum_ite_eq ((x i).j) (a i))
  · simp [h]
#print axioms hist_sum
end FourSelmer.Sample
