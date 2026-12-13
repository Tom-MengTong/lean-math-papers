import PrimeGaps07998.Multiplicities

/-! Uniform binary rank bound for a grid of at most sixteen coordinates and for each individual tag. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

def bits (L : ℝ) := ⌈100*L⌉₊
variable {L c C : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Sets ι} {I : Finset ι}

theorem Ample.bits_le (h : Ample L c C) : (bits L:ℝ) ≤ B L^2 := by
  have hl := h.lp
  have he : (bits L:ℝ) < 100*L+1 := Nat.ceil_lt_add_one (by positivity)
  nlinarith [h.bl,h.big]

theorem Ample.bits_card (h : Ample L c C) {n : ℕ} (hn : (n:ℝ) ≤ p L 32) :
    n < 2^bits L := by
  have hl := h.lp
  have hb : 100*L ≤ (bits L:ℝ) := Nat.le_ceil _
  have hv : 1/2 ≤ log 2 := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have hu := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (bits L))
  have hh : p L 32 < (2:ℝ)^bits L := by
    rw [← log_lt_log_iff (pos _ _) (by positivity),plog,log_pow]
    linarith
  exact_mod_cast hn.trans_lt hh

theorem Ample.grid_bits (h : Ample L c C) (hd : Fintype.card ι ≤ 16) (ha : Positive A)
    (hs : ∀ x ∈ grid A I, (prodAt I x:ℝ) ≤ p L 2) :
    (grid A I).card < 2^bits L := by
  let U := Icc 1 ⌊p L 2⌋₊
  have hv : grid A I ⊆ Fintype.piFinset (fun _ : ι => U) := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨ha.pos_grid hx i,Nat.le_floor ?_⟩
    have hu : x i ≤ prodAt univ x := Nat.le_of_dvd (ha.prod_grid hx univ)
      (dvd_prod_of_mem x (mem_univ _))
    rw [prod_full hx] at hu
    exact (Nat.cast_le.mpr hu).trans (hs x hx)
  apply h.bits_card
  refine (Nat.cast_le.mpr (card_le_card hv)).trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]
  have hu : (U.card:ℝ) ≤ p L 2 := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (pos _ _).le
  refine (pow_le_pow_left₀ (by positivity) hu _).trans
    ((pow_le_pow_right₀ (pone h.lp.le (by norm_num)) hd).trans_eq ?_)
  rw [ppow];norm_num

end PrimeGaps.HB
