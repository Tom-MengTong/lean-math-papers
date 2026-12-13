import PrimeGaps07998.Collect

/-! Expose a chosen slot, keeping every other coordinate labeled. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def others (i : ι) := ({i} : Finset ι)ᶜ
def oneAt (i : ι) (m : ℕ) : Tuple ι := fun j => if j = i then m else 1
def inject (i : ι) (v : Tuple ι) (m : ℕ) := glue (others i) v (oneAt i m)

theorem sum_one (i : ι) (A : Sets ι) (F : Tuple ι → ℝ) :
    ∑ u ∈ grid A {i}, F u = ∑ m ∈ A i, F (oneAt i m) := by
  symm
  refine sum_bij' (fun m _ => oneAt i m) (fun u _ => u i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    refine mem_grid.mpr ⟨?_,?_⟩
    · simpa [oneAt] using hm
    · intro j hj
      simp [oneAt,show j ≠ i by simpa using hj]
  · exact fun u hu => (mem_grid.mp hu).1 i (mem_singleton_self i)
  · intro m _
    simp [oneAt]
  · intro u hu
    funext j
    by_cases hj : j = i
    · simp [oneAt,hj]
    · simp [oneAt,hj,(mem_grid.mp hu).2 j (by simpa using hj)]

theorem sum_inject (i : ι) (A : Sets ι) (F : Tuple ι → ℝ) :
    ∑ x ∈ full A, F x = ∑ v ∈ grid A (others i), ∑ m ∈ A i, F (inject i v m) := by
  rw [split_sum A (others i)]
  refine sum_congr rfl fun v hv => ?_
  rw [show (others i)ᶜ = {i} by simp [others]]
  exact sum_one i A (fun u => F (glue (others i) v u))

theorem inject_self (i : ι) (v : Tuple ι) (m : ℕ) : inject i v m i = m := by
  simp [inject,others,glue,oneAt]

theorem inject_else {i j : ι} (h : j ≠ i) (v : Tuple ι) (m : ℕ) :
    inject i v m j = v j := by simp [inject,others,glue,h]

theorem inject_prod (i : ι) (v : Tuple ι) (m : ℕ) :
    prodAt univ (inject i v m) = prodAt (others i) v * m := by
  rw [prod_split (others i),show (others i)ᶜ = {i} by simp [others],prodAt,prodAt,prod_singleton,
    inject_self]
  exact congrArg (· * m) (prod_congr rfl fun _ hj => inject_else (by simpa [others] using hj) v m)

theorem inject_erase (G : Finset ι) (i : ι) (v : Tuple ι) (m : ℕ) :
    prodAt (G.erase i) (inject i v m) = prodAt (G.erase i) v :=
  prod_congr rfl fun _ hj => inject_else (mem_erase.mp hj).1 v m

theorem inject_wt (i : ι) (v : Tuple ι) (m : ℕ) (f : Weights ι) :
    wtAt univ f (inject i v m) = wtAt (others i) f v * f i m := by
  rw [inject,wt_all,show (others i)ᶜ = {i} by simp [others]]
  simp [wtAt,oneAt]

end PrimeGaps.HB
