import PrimeGaps07998.Tuples
import PrimeGaps07998.CutLevels

/-! Factor the weight and the selected product across an arbitrary split. The gate is tested on the selected product only. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Sets ι} {I : Finset ι} {u v : Tuple ι}

def combined (y z : ℝ) (n : ℕ) := saw (y/n) (z/n)
theorem separated (y z : ℝ) (n m : ℕ) : combined y z (n*m) = kernel y z n m := by
  simp only [combined,kernel,Nat.cast_mul]

theorem prod_full (hu : u ∈ grid A I) : prodAt univ u = prodAt I u := by
  rw [prodAt,← prod_mul_prod_compl I,prod_eq_one (s:=Iᶜ) (fun i hi =>
    (mem_grid.mp hu).2 i (mem_compl.mp hi)),mul_one];rfl

theorem prod_merged (hu : u ∈ grid A I) (hv : v ∈ grid A Iᶜ) (G : Finset ι) :
    prodAt G (glue I u v) = prodAt G u * prodAt G v := by
  rw [prodAt,prodAt,prodAt,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · simp [glue,hi,(mem_grid.mp hv).2 i (by simp [hi])]
  · simp [glue,hi,(mem_grid.mp hu).2 i hi]

theorem prod_all (hu : u ∈ grid A I) (hv : v ∈ grid A Iᶜ) :
    prodAt univ (glue I u v) = prodAt I u * prodAt Iᶜ v := by
  rw [prod_merged hu hv,prod_full hu,prod_full hv]

theorem wt_all (I : Finset ι) (f : Weights ι) (u v : Tuple ι) :
    wtAt univ f (glue I u v) = wtAt I f u * wtAt Iᶜ f v := by
  rw [wtAt,← prod_mul_prod_compl I]
  exact congrArg₂ (· * ·) (prod_congr rfl (fun i hi => by simp [glue,hi]))
    (prod_congr rfl (fun i hi => by simp [glue,mem_compl.mp hi]))

def total (A : Sets ι) (G : Finset ι) (f : Weights ι) (N T : ℕ) (y z : ℝ) :=
  ∑ x ∈ full A, wtAt univ f x * gate N T (prodAt G x) * combined y z (prodAt univ x)

theorem divided (A : Sets ι) (G I : Finset ι) (f : Weights ι) (N T : ℕ) (y z : ℝ) :
    total A G f N T y z =
      ∑ u ∈ grid A I, ∑ v ∈ grid A Iᶜ, wtAt I f u * wtAt Iᶜ f v *
        gate N T (prodAt G u * prodAt G v) * kernel y z (prodAt I u) (prodAt Iᶜ v) := by
  rw [total,split_sum A I]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  rw [wt_all,prod_all hu hv,prod_merged hu hv,separated]

end PrimeGaps.HB
