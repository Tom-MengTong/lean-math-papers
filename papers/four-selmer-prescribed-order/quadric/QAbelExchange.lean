import QAbelProduct
import QUniform

/-! Exact transfer of the compatible-address sums from unweighted
prefixes to the prescribed complex product weight. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Smooth
open Expand
noncomputable section

variable {F : Form} {R : ℕ}
lemma in_whole {j : Four ℕ} (hj : j ∈ mesh F.P) :
    (piece F j).T ⊆ (whole F).T := by
  intro x hx
  obtain ⟨t,v⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨?_,v⟩
  simp only [mesh,mem_product,mem_range] at hj
  simp only [piece,Rect.cube,mem_product,initialBlock,mem_Ico] at t
  simp only [whole,full_box,Quad.cube,Quad.interval,mem_product,mem_Icc]
  omega

lemma transfer {j : Four ℕ} (hj : j ∈ mesh F.P) (φ : Pt → ℂ) :
    (∑ x ∈ (whole F).T, if x ∈ (piece F j).cube then φ x else 0) =
      ∑ x ∈ (piece F j).T, φ x := by
  rw [←sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  constructor
  · intro hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp hx).1).2⟩
  intro hx
  exact mem_filter.mpr ⟨in_whole hj hx,(mem_filter.mp hx).1⟩

def total (F : Form) (w : Weight) (s : Vec4 R) :=
  ∑ x ∈ (whole F).T with Quad.resid R x = s, weight w F.P x

theorem exchange (F : Form) (w : Weight) (s : Vec4 R) :
    total F w s = ∑ j ∈ mesh F.P, coefficient w F.P j * (rectMass (piece F j) s:ℂ) := by
  simp_rw [←rect_mass_eq]
  trans ∑ x ∈ (whole F).T, weight w F.P x * address s x
  · simp only [total,sum_filter,address,mul_ite,mul_one,mul_zero]
  trans ∑ x ∈ (whole F).T, ∑ j ∈ mesh F.P,
    if x ∈ (piece F j).cube then coefficient w F.P j * address s x else 0
  · refine sum_congr rfl fun x hx => ?_
    rw [←decompose F w (mem_filter.mp hx).1,sum_mul]
    simp only [ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  exact transfer hj (fun x => coefficient w F.P j * address s x)

lemma evaluate {f g : Four ℕ → ℂ} {P : ℕ} {B C : ℝ}
    (a : ∑ j ∈ mesh P, ‖f j‖ ≤ C) (b : 0 ≤ B) (u : ∀ j ∈ mesh P, ‖g j‖ ≤ B) :
    ‖∑ j ∈ mesh P, f j * g j‖ ≤ C * B := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a b)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (u j hj) (norm_nonneg _)

#print axioms exchange
end
end FourSelmer.Arc.Smooth
