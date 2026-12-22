import QBox
import QSpecial
import RowJoint
/-! Close the integer point input of the two-source comparison.
The same weight 1 and the same absolute constant work at every radius. -/
open Finset Real FourSelmer.NormGrid FourSelmer.Replace
namespace FourSelmer.Arc.Expand
noncomputable section
variable {G : Quad} {K A : ℝ}

lemma D_one (h : G.Size) : (1:ℝ) ≤ G.D := by exact_mod_cast h.c.1.trans h.c.2

lemma main_bound (h : G.Size) (hk : 7200 ≤ K) :
    (G.T.card:ℝ) ≤ G.main K := by
  apply (Box.points G h).trans
  have ht : 1 ≤ 2*(G.P:ℝ) := by
    have hp : (2:ℝ) ≤ G.P := by exact_mod_cast h.big
    linarith
  unfold Quad.main
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg ht)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact hk.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (D_one h)))

lemma enlarge (h : G.Size) (ha : 0 < A) (hak : A ≤ K) (R : ℕ) :
    A * scale G R ≤ G.err K R := by
  unfold Quad.err scale
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul hak (pow_le_pow_right₀ (D_one h) (by decide : 6 ≤ 7))
    (by positivity) (ha.le.trans hak)

lemma mass_bound {R : ℕ} (s : Vec4 R) : |mass G s| ≤ (G.T.card:ℝ) := by
  simp only [mass,fiberMass,sum_const,nsmul_eq_mul,mul_one]
  rw [abs_of_nonneg (by positivity)]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem common : ∃ K : ℝ, 7200 ≤ K ∧ ∀ G : Quad, G.Size → G.Common (fun _ => 1) K := by
  obtain ⟨A,hA,ha⟩ := uniform
  let K := max 7200 A
  have hk : 7200 ≤ K := le_max_left _ _
  refine ⟨K,hk,?_⟩
  intro G h R _ hr
  by_cases he : ∃ s : Vec4 R, G.good s
  · obtain ⟨s,hs⟩ := he
    exact ⟨mass G s,fun _ => (mass_bound s).trans (main_bound h hk),
      fun t ht => (ha G h R hr t s ht hs).trans (enlarge h hA (le_max_right _ _) R)⟩
  · exact ⟨0,fun _ => by rw [abs_zero]; exact (Nat.cast_nonneg _).trans (main_bound h hk),
      fun t ht => (he ⟨t,ht⟩).elim⟩

theorem estimate : ∃ K : ℝ, 1 ≤ K ∧ ∀ F : ℝ, K ≤ F → Quad.Estimate F := by
  obtain ⟨K,hK,h⟩ := common
  refine ⟨K,by linarith,fun F hf _ _ =>
    ⟨K,fun _ => 1,by linarith,hf,fun _ => zero_le_one,fun _ _ _ => le_rfl,fun G _ => h G⟩⟩

#print axioms common
#print axioms estimate
end
end FourSelmer.Arc.Expand
