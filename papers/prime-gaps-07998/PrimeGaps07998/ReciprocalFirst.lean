import PrimeGaps07998.Reciprocal

/-! Nonstationary reciprocal differences. A zero determinant has to be
removed separately. For nonzero small G this recovers O(A/G). -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Finset

theorem reciprocal_first_pos {X A : ℝ} {a b : ℤ} (hx : 0 < X) (ha : 0 < A)
    (hl : A ≤ a) (hu : (b:ℝ)+1 ≤ 4*A) (hs : 2*X ≤ A^2) :
    ‖segment (sample (reciprocal X)) a b‖ ≤ 96*A^2/X := by
  let d := X/(4*A)^2
  have hd : 0 < d := by unfold d; positivity
  let f := sample (reciprocal X)
  have hi (n : ℤ) (hn : n ∈ Icc a b) :
      inc f n = -(X / ((n:ℝ)*((n:ℝ)+1))) := by
    have hn' := ha.trans_le (hl.trans (Int.cast_le.mpr (mem_Icc.mp hn).1))
    unfold inc f sample reciprocal
    push_cast
    field_simp
    ring
  have hh : d ≤ 1/2 := by
    unfold d
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hb (n : ℤ) (hn : n ∈ Icc a b) :
      d ≤ step f (-1) n ∧ step f (-1) n ≤ 1-d := by
    have hn' := hl.trans (Int.cast_le.mpr (mem_Icc.mp hn).1)
    have hn0 := ha.trans_le hn'
    have hn1 : (n:ℝ) ≤ b := Int.cast_le.mpr (mem_Icc.mp hn).2
    have h0 : X/((n:ℝ)*(n+1)) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 : d ≤ X/((n:ℝ)*(n+1)) := by
      unfold d
      rw [sq]
      gcongr <;> linarith
    change d ≤ inc f n - ((-1:ℤ):ℝ) ∧ inc f n - ((-1:ℤ):ℝ) ≤ 1-d
    rw [hi n hn]
    push_cast
    constructor <;> linarith
  have hm (n : ℤ) (hn : n ∈ Ico a b) :
      step f (-1) n ≤ step f (-1) (n+1) := by
    obtain ⟨hn0,hn1⟩ := mem_Ico.mp hn
    have hp := ha.trans_le (hl.trans (Int.cast_le.mpr hn0))
    change inc f n - ((-1:ℤ):ℝ) ≤ inc f (n+1) - ((-1:ℤ):ℝ)
    rw [hi n (mem_Icc.mpr ⟨hn0,hn1.le⟩),hi (n+1) (mem_Icc.mpr ⟨by omega,by omega⟩)]
    push_cast
    gcongr <;> linarith
  refine (kusmin f (-1) hd hb hm).trans_eq ?_
  unfold d
  field_simp
  ring

theorem reciprocal_first {X A : ℝ} {a b : ℤ} (hx : X ≠ 0) (ha : 0 < A)
    (hl : A ≤ a) (hu : (b:ℝ)+1 ≤ 4*A) (hs : 2*|X| ≤ A^2) :
    ‖segment (sample (reciprocal X)) a b‖ ≤ 96*A^2/|X| := by
  rw [reciprocal_abs]
  exact reciprocal_first_pos (abs_pos.mpr hx) ha hl hu hs

end PrimeGaps.Osc
