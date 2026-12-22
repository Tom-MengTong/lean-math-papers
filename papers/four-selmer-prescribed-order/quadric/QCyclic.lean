import QSection
import QWeyl
import ConicInversion
/-! Exact Fourier expansion of a terminal interval of inverse residues.
The total absolute weight, including frequency zero, is logarithmic. -/
open Finset Real
namespace FourSelmer.Arc.Farey
noncomputable section
variable {m P : ℕ} [NeZero m]

lemma terminal (k : ℕ) (z : ZMod m) :
    ∑ u : ZMod m, Conic.arc (m-k) u * ZMod.stdAddChar (u*((k:ZMod m)-z)) =
      if k ≤ z.val then (m:ℂ) else 0 := by
  simp only [Conic.arc,sum_mul,←AddChar.map_add_eq_mul]
  rw [sum_comm]
  have he : ∀ i ∈ range (m-k), (∑ u : ZMod m,
      ZMod.stdAddChar (u*(i:ZMod m) + u*((k:ZMod m)-z))) = if i+k=z.val then (m:ℂ) else 0 := by
    intro i hi
    have hi' : i+k < m := by simp only [mem_range] at hi; omega
    have ht : (i:ZMod m)+k-z=0 ↔ i+k=z.val := by
      rw [sub_eq_zero,← Nat.cast_add]
      constructor
      · intro h; exact (ZMod.val_natCast_of_lt hi').symm.trans (congrArg ZMod.val h)
      · intro h; rw [h,ZMod.natCast_zmod_val]
    simp_rw [←mul_add,←add_sub_assoc,mul_comm _ ((_+_:ZMod m)-z)]
    rw [Conic.line_orthogonal]
    simp only [ht]
  rw [sum_congr rfl he]
  by_cases h : k ≤ z.val
  · have hz := z.val_lt
    rw [sum_eq_single_of_mem (z.val-k) (mem_range.mpr (by omega))]
    · simp [h,Nat.sub_add_cancel h]
    · intro j _ hj; exact ite_eq_right (by omega)
  rw [ite_eq_right h]
  exact sum_eq_zero (fun i _ => ite_eq_right (by omega))

lemma terminal_cost (l : Den P) (k : ℕ) :
    ∑ u : ZMod l.val, ‖Conic.arc (l.val-k) u‖ ≤ l.val * (3 * L P) := by
  have hl := den_pos l
  have hp := hl.trans_le (den_le l)
  have hm := Conic.mass_le (one_dvd l.val) (l.val-k)
  have ht := L_one hp
  have hlog : 1+log (l.val:ℝ) ≤ L P := by
    unfold L
    apply add_le_add le_rfl
    have hl' : (0:ℝ) < l.val := by exact_mod_cast hl
    have hb : (l.val:ℝ) ≤ P := by exact_mod_cast den_le l
    exact Real.log_le_log hl' (by linarith)
  have hb : Conic.band l.val 1 = univ.erase 0 := by
    ext u; simp [Conic.band]
  rw [←add_sum_erase _ _ (mem_univ (0:ZMod l.val)),Conic.arc_zero,Complex.norm_natCast,←hb]
  change _ + Conic.mass l.val 1 _ ≤ _
  rw [Nat.cast_one,one_mul,Conic.budget] at hm
  have h₁ : ((l.val-k:ℕ):ℝ) ≤ l.val := by exact_mod_cast Nat.sub_le l.val k
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) l.val),
     mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) l.val)]

#print axioms terminal
#print axioms terminal_cost
end
end FourSelmer.Arc.Farey
