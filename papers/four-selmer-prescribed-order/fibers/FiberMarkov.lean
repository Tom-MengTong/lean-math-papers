import FiberTests
open Finset
noncomputable section
namespace FourSelmer.Fibers
variable {I J X : Type} [DecidableEq X]
  {S : Finset X} {p : I → J → X} {b : I → J → X → ℂ}
  {P P' : Finset I} {D D' : Finset J} {C : ℝ}

def uniform (P : Finset I) (D : Finset J) (S : Finset X) (p : I → J → X)
    (b : I → J → X → ℂ) (C : ℝ) :=
  ∀ u : X → ℂ, (∀ x, ‖u x‖ ≤ 1) → weighted P D (defect S p b u) C

omit [DecidableEq X] in
lemma uniform.flip (h : uniform P D S p b C) :
    uniform D P S (fun j i => p i j) (fun j i => b i j) C :=
  fun u hu => (h u hu).flip

lemma uniform.total (h : uniform P D S p b C) (hp : P' ⊆ P) (hd : D' ⊆ D) :
    (∑ i ∈ P', cost S p b D' i) ≤ (S.card+1:ℝ)*C := by
  unfold cost
  rw [sum_add_distrib,sum_comm,add_mul,one_mul,←nsmul_eq_mul,←sum_const]
  refine add_le_add (sum_le_sum fun x _ =>
    (h (delta x) (fun y => by unfold delta; split <;> simp)).rows hp hd)
    ((h (outside S) (fun y => by unfold outside; split <;> simp)).rows hp hd)

theorem uniform.fibers (h : uniform P D S p b C) (hp : P' ⊆ P) (hd : D' ⊆ D)
    (ε : ℝ) :
    ∃ bad : Finset I, bad ⊆ P' ∧ (bad.card:ℝ)*ε ≤ (S.card+1:ℝ)*C ∧
      ∀ i ∈ P', i ∉ bad → ∀ u : X → ℂ, (∀ x, ‖u x‖ ≤ 1) →
        ‖∑ j ∈ D', defect S p b u i j‖ ≤ ε := by
  classical
  let bad := P'.filter (fun i => ε < cost S p b D' i)
  have hs : bad ⊆ P' := filter_subset _ _
  refine ⟨bad,hs,?_,?_⟩
  · rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ (h.total hp hd)
    exact (sum_le_sum (s:=bad) fun i hi => (mem_filter.mp hi).2.le).trans
      (sum_le_sum_of_subset_of_nonneg hs fun i _ _ => by
        unfold cost
        exact add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  · intro i hi hn u hu
    exact (control S p b D' i u hu).trans (le_of_not_gt fun hl => hn (mem_filter.mpr ⟨hi,hl⟩))
#print axioms uniform.flip
#print axioms uniform.fibers
end FourSelmer.Fibers
