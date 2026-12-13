import PrimeGaps07998.Allowances

/-! Labeled products with a unit in each inactive coordinate. Equal products never identify two tuples. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Tuple (ι : Type) := ι → ℕ
abbrev Sets (ι : Type) := ι → Finset ℕ
abbrev Weights (ι : Type) := ι → ℕ → ℝ

def grid (A : Sets ι) (I : Finset ι) :=
  Fintype.piFinset fun i => if i ∈ I then A i else {1}
def full (A : Sets ι) := Fintype.piFinset A
def takeOn (I : Finset ι) (x : Tuple ι) : Tuple ι := fun i => if i ∈ I then x i else 1
def glue (I : Finset ι) (x y : Tuple ι) : Tuple ι := fun i => if i ∈ I then x i else y i
def prodAt (I : Finset ι) (x : Tuple ι) := ∏ i ∈ I, x i
def wtAt (I : Finset ι) (f : Weights ι) (x : Tuple ι) := ∏ i ∈ I, f i (x i)
def Positive (A : Sets ι) := ∀ i, ∀ a ∈ A i, 0 < a

variable {A : Sets ι} {I : Finset ι} {x : Tuple ι}
theorem mem_full : x ∈ full A ↔ ∀ i, x i ∈ A i := Fintype.mem_piFinset

theorem mem_grid : x ∈ grid A I ↔ (∀ i ∈ I, x i ∈ A i) ∧ (∀ i ∉ I, x i = 1) := by
  rw [grid,Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨h,g⟩ i
    by_cases hi : i ∈ I
    · simpa [hi] using h i hi
    · simpa [hi] using g i hi

theorem proj_mem (I : Finset ι) (hx : x ∈ full A) : takeOn I x ∈ grid A I :=
  mem_grid.mpr ⟨fun i hi => by simpa [takeOn,hi] using mem_full.mp hx i,
    fun i hi => by simp [takeOn,hi]⟩

theorem split_sum (A : Sets ι) (I : Finset ι) (f : Tuple ι → ℝ) :
    ∑ x ∈ full A, f x =
      ∑ u ∈ grid A I, ∑ v ∈ grid A Iᶜ, f (glue I u v) := by
  rw [← sum_product']
  refine sum_bij' (fun x _ => (takeOn I x,takeOn Iᶜ x)) (fun w _ => glue I w.1 w.2)
    (fun _ hx => mem_product.mpr ⟨proj_mem _ hx,proj_mem _ hx⟩) ?_ ?_ ?_ ?_
  · rintro ⟨u,v⟩ hw
    obtain ⟨hu,hv⟩ := mem_product.mp hw
    refine mem_full.mpr fun i => ?_
    by_cases hi : i ∈ I
    · simpa [glue,hi] using (mem_grid.mp hu).1 i hi
    · simpa [glue,hi] using (mem_grid.mp hv).1 i (mem_compl.mpr hi)
  · intro x _
    funext i
    by_cases hi : i ∈ I <;> simp [glue,takeOn,hi]
  · rintro ⟨u,v⟩ hw
    obtain ⟨hu,hv⟩ := mem_product.mp hw
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ I
    · simp [glue,takeOn,hi]
    · simp [takeOn,hi]
      exact ((mem_grid.mp hu).2 i hi).symm
    · simp only [takeOn,mem_compl,hi,not_true_eq_false,↓reduceIte]
      exact ((mem_grid.mp hv).2 i (by simp [hi])).symm
    · simp [glue,takeOn,hi]
  · intro x _
    have he : glue I (takeOn I x) (takeOn Iᶜ x) = x := by
      funext i
      by_cases hi : i ∈ I <;> simp [glue,takeOn,hi]
    exact congrArg f he.symm

end PrimeGaps.HB
