import PrimeGaps07998.RosserWindow
import PrimeGaps07998.MaskGood

/-! Bijection to clipped comparison masks. Both signed factors and the
literal window remainder are unchanged under the bijection. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Radical LocalMass Finset Real Masks
open scoped Classical
variable {L t : ℝ} {A B : Finset ℕ}

def side (L t : ℝ) := (small ⌊exp L⌋₊).powerset.filter fun A => level A ≤ t*L
def rows (L : ℝ) := side L 0.993
def cols (L : ℝ) := side L 0.250
def cells (L : ℝ) := ((rows L) ×ˢ (cols L)).filter fun w => tight L w.1 w.2
def delta (L : ℝ) (A B : Finset ℕ) := Upper.rem (Upper.squareSet L) L (value A * value B)

theorem mem_side : A ∈ side L t ↔ A ⊆ small ⌊exp L⌋₊ ∧ level A ≤ t*L := by
  simp [side]

theorem side_prime (ha : A ∈ side L t) : AllPrime A :=
  (primes _).sub (mem_side.mp ha).1

theorem clip_eq (hl : 0 < L) (ht : t ≤ 1.242) (ha : A ∈ side L t) : clip L A = A := by
  have hh := (mem_side.mp ha).2
  exact ite_eq_left (large_count hl (by unfold scale;linarith only [hh,mul_le_mul_of_nonneg_right ht hl.le]))

theorem mem_cells {z : Finset ℕ × Finset ℕ} :
    z ∈ cells L ↔ (z.1 ∈ rows L ∧ z.2 ∈ cols L) ∧ tight L z.1 z.2 := by
  simp only [cells,mem_filter,mem_product]

theorem sum_bijection (hl : 0 < L) (f : Finset ℕ → ℝ) :
    (∑ z ∈ cells L, f (z.1 ∪ z.2)) =
    ∑ P ∈ support (scale L) ⌊exp L⌋₊, f P := by
  refine sum_bij (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨⟨ha,hb⟩,_,ht⟩ := mem_cells.mp hz
    exact mem_support.mpr ⟨union_subset (mem_side.mp ha).1 (mem_side.mp hb).1,ht⟩
  · intro z hz w hw e
    have h := active_unique (mem_cells.mp hz).2.1 (mem_cells.mp hw).2.1 e
    exact Prod.ext h.1 h.2
  · intro P hp
    obtain ⟨ha,hg⟩ := mem_support.mp hp
    obtain ⟨A,B,rfl,h⟩ := exists_active L P
    obtain ⟨hu,hv⟩ := h.budget hl.le hg
    exact ⟨(A,B),mem_cells.mpr ⟨⟨mem_side.mpr ⟨subset_union_left.trans ha,hu⟩,
      mem_side.mpr ⟨subset_union_right.trans ha,hv⟩⟩,h,hg⟩,rfl⟩

theorem sign_le (P : Finset ℕ) : |sign P| ≤ 1 := by simp [sign,abs_pow]

theorem error_exact (hl : 0 < L) :
    error L = pair (rows L) (cols L)
      (mask (fun A B => tight L (clip L A) (clip L B)) (delta L)) sign sign := by
  rw [error,← sum_bijection hl]
  trans ∑ z ∈ cells L, sign z.1 * sign z.2 * delta L z.1 z.2
  · refine sum_congr rfl fun z hz => ?_
    have hd := (mem_cells.mp hz).2.1.sep
    rw [sign,sign,sign,card_union_of_disjoint hd,pow_add,delta,value,prod_union hd]
    rfl
  · rw [cells,sum_filter,sum_product]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    change (if tight L a b then _ else _) = _
    rw [mask,clip_eq hl (by norm_num) (show a ∈ side L 0.993 from ha),
      clip_eq hl (by norm_num) (show b ∈ side L 0.250 from hb)]
    split <;> simp

theorem transfer_price :
    ∃ d : ℕ, ∀ (L E : ℝ) (k : ℕ), 0 < L → 0 ≤ E → (rows L).card < 2^k →
      Bound (rows L) (cols L) (delta L) E → |error L| ≤ ((k:ℝ)+2)^d * E := by
  obtain ⟨d,hd⟩ := formula.bound
  refine ⟨d,?_⟩
  intro L E k hl he hk h
  rw [error_exact hl]
  exact hd L _ _ _ _ k hk he h sign sign sign_le sign_le

end PrimeGaps.Rosser
