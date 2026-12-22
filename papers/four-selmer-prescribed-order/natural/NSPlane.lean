import NSBounds
import ORTest

/-! The joint law of the first two coordinates, restricted to an order. -/
open Real Finset FourSelmer.Flip FourSelmer.GivenRank
noncomputable section
open scoped Classical
namespace FourSelmer.Natural

def plane (U : Set (ℕ × ℕ)) : ℝ :=
  ∑' r, mu r * kernel r {j | (r,j) ∈ U}

def select (m : ℕ) (S : Set ℕ) : Set (ℕ × ℕ) :=
  {x | x.1+x.2=2*m ∧ x.1-m ∈ S}

lemma selected (m : ℕ) (S : Set ℕ) {r : ℕ} (hr : r < m ∨ 2*m < r) :
    kernel r {j | (r,j) ∈ select m S} = 0 := by
  unfold kernel
  refine sum_eq_zero (fun j hj => ite_eq_right ?_)
  have := mem_range.mp hj
  simp only [Set.mem_ofPred_eq,select]
  omega

lemma cell {m k : ℕ} (S : Set ℕ) (hk : k ≤ m) :
    mu (m+k) * kernel (m+k) {j | (m+k,j) ∈ select m S} =
      prefactor m * (if k ∈ S then weight m k else 0) := by
  have h (j : ℕ) : (m+k,j) ∈ select m S ↔ j=m-k ∧ k ∈ S := by
    simp only [select,Set.mem_ofPred_eq,Nat.add_sub_cancel_left]
    exact and_congr_left (fun _ => by omega)
  simp only [kernel,Set.mem_ofPred_eq,h]
  rw [sum_eq_single_of_mem (m-k) (mem_range.mpr (by omega))]
  · by_cases b : k ∈ S
    · simpa [b] using slice hk
    · simp [b]
  · intro j _ hj
    simp [hj]

lemma order_plane (m : ℕ) (S : Set ℕ) :
    plane (select m S) = prefactor m * part m S := by
  let L := (range (m+1)).image (m+·)
  have a (r : ℕ) (hr : r ∉ L) : r < m ∨ 2*m < r := by
    by_contra! w
    exact hr (mem_image.mpr ⟨r-m,mem_range.mpr (by omega),by omega⟩)
  rw [plane, tsum_eq_sum (s:=L) (by
    intro r hr
    exact mul_eq_zero_of_right _ (selected m S (a r hr)))]
  unfold L part
  rw [sum_image (fun i _ j _ hij => Nat.add_left_cancel hij),mul_sum]
  exact sum_congr rfl (fun k hk => cell S (Nat.le_of_lt_succ (mem_range.mp hk)))

lemma order_zero (m : ℕ) :
    plane (select m Set.univ) = prefactor m * normal m := by rw [order_plane,part_all]

#print axioms order_plane
end FourSelmer.Natural
