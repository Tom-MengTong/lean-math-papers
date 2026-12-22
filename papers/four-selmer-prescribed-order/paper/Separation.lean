import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Pi

/-! A missing vector in the zero-sum hyperplane gives a nonempty proper
support on which every column has zero sum. The ambient vectors on ℕ
are extended by zero outside the finite coordinate set. -/

open Finset
namespace FourSelmer
noncomputable section

abbrev F₂ := ZMod 2
abbrev Vec := ℕ → F₂

def plane (P : Finset ℕ) : Submodule F₂ Vec where
  carrier := {v | (∀ i ∉ P, v i = 0) ∧ ∑ i ∈ P, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun i hi => by simp [hx.1 i hi,hy.1 i hi],
      by simp only [Pi.add_apply,sum_add_distrib,hx.2,hy.2,add_zero]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun i hi => by simp [hx.1 i hi],
      by simp only [Pi.smul_apply,← Finset.smul_sum,hx.2,smul_zero]⟩

theorem two_cases : ∀ a : F₂, a = 0 ∨ a = 1 := by decide

def supportOf (P : Finset ℕ) (f : Vec →ₗ[F₂] F₂) :=
  P.filter fun i => f (Pi.single i 1) = 1

theorem sum_support {P : Finset ℕ} {v : Vec} (hv : v ∈ plane P) (f : Vec →ₗ[F₂] F₂) :
    ∑ i ∈ supportOf P f, v i = f v := by
  have he : (∑ i ∈ P, v i • (Pi.single i 1 : Vec)) = v := by
    ext j
    rw [Finset.sum_apply]
    by_cases h : j ∈ P
    · rw [sum_eq_single_of_mem j h]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi.symm]
    · rw [hv.1 j h]
      exact sum_eq_zero fun i hi => by
        simp [Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact h hi)]
  conv_rhs => rw [← he,map_sum]
  rw [supportOf,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rcases two_cases (f (Pi.single i 1)) with h|h <;> simp [h]

/-- The orthogonal vector is represented by the support R of a separating
functional in the coordinate dual basis. No assumption on the rank of
the column family other than failure to span is made. -/
theorem separating_support {P : Finset ℕ} {C : Set Vec} (hc : C ⊆ (plane P : Set Vec))
    (hfail : Submodule.span F₂ C ≠ plane P) :
    ∃ R : Finset ℕ, R ⊆ P ∧ R.Nonempty ∧ (P \ R).Nonempty ∧
      ∀ v ∈ C, ∑ i ∈ R, v i = 0 := by
  have hle : Submodule.span F₂ C ≤ plane P := Submodule.span_le.mpr hc
  have hn : ¬ plane P ≤ Submodule.span F₂ C := fun h => hfail (le_antisymm hle h)
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp (show ¬ (plane P : Set Vec) ⊆
    (Submodule.span F₂ C : Set Vec) from hn)
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hv'
  have hne : ∑ i ∈ supportOf P f, v i ≠ 0 := (sum_support hv f).trans_ne hf
  have hs : supportOf P f ⊆ P := filter_subset _ _
  refine ⟨supportOf P f,hs,nonempty_iff_ne_empty.mpr ?_,?_,?_⟩
  · intro h
    exact hne (by rw [h,sum_empty])
  · by_contra h
    have hh : P ⊆ supportOf P f := fun i hi => by
      by_contra he
      exact h ⟨i,mem_sdiff.mpr ⟨hi,he⟩⟩
    exact hne (by rw [Subset.antisymm hs hh]; exact hv.2)
  · intro w hw
    exact (sum_support (hc hw) f).trans (hker (Submodule.subset_span hw))

#print axioms separating_support
end
end FourSelmer
