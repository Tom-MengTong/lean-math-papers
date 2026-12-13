import PrimeGaps07998.FineBox

/-! Sum over every fine box once, keeping the same tuple weights and both hard endpoints. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Sets ι} {G : Finset ι} {f : Weights ι} {w : ι → ℝ}
  {L t c C d y z : ℝ} {x : Tuple ι}

def bins (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ) :=
  Fintype.piFinset (fun _ : ι => range (⌊128*L⌋₊+1))
def tuplePrice (L : ℝ) := B L^132*goal L

theorem bins_card (h : Ample L c C) (hd : Fintype.card ι ≤ 16) :
    ((bins ι L).card:ℝ) ≤ B L^32 := by
  have hl := h.lp
  have he : (⌊128*L⌋₊:ℝ)+1 ≤ B L^2 := by
    nlinarith [h.big,h.bl,Nat.floor_le (by positivity : 0 ≤ 128*L)]
  rw [bins,Fintype.card_piFinset,prod_const,card_univ,card_range,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one]
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.one (by omega)

def Bounded (L : ℝ) (A : Sets ι) := ∀ i, ∀ n ∈ A i, (n:ℝ) ≤ p L 2

theorem total_boxes (h : Ample L c C) (hu : Bounded L A) (G : Finset ι) (f : Weights ι)
    (N T : ℕ) (y z : ℝ) :
    total A G f N T y z = ∑ j ∈ bins ι L, total (box A j) G f N T y z := by
  have hm : ∀ a ∈ full A, idAt a ∈ bins ι L := fun a ha => Fintype.mem_piFinset.mpr
    fun i => mem_range.mpr (Nat.lt_succ_of_le (batch_le h.lp (hu i _ (mem_full.mp ha i))))
  unfold total
  rw [← sum_fiberwise_of_maps_to hm]
  exact sum_congr rfl fun j _ => by rw [box_full]

theorem tuple_total (h : Ample L c C) (u : Profile L t A G f) (hu : Bounded L A)
    (be : Regime L y z (exp (t*L))) :
    |total A G f (cutoff L β) (top L t y) y z| ≤ tuplePrice L := by
  rw [total_boxes h hu]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ =>
    frame_total h (u.restrict j) (u.sizes h.lp j) be).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (bins_card h u.dim) (box_pos L).le).trans_eq ?_
  unfold boxPrice tuplePrice
  ring

end PrimeGaps.HB
