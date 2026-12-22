import QuadraticPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum

/-! The interval factor in the box lemma. No restriction on the
length of the interval relative to the modulus. -/
open Finset Real
open scoped ComplexConjugate
namespace FourSelmer.Conic
noncomputable section
variable {m : ℕ} [NeZero m]

def arc (N : ℕ) (u : ZMod m) := ∑ j ∈ range N, ZMod.stdAddChar (u*(j:ZMod m))

@[simp] theorem arc_zero (N : ℕ) : arc N (0:ZMod m) = (N:ℂ) := by
  simp [arc,AddChar.map_zero_eq_one]

theorem arc_neg (N : ℕ) (u : ZMod m) : ‖arc N (-u)‖ = ‖arc N u‖ := by
  have he : arc N (-u) = conj (arc N u) := by
    unfold arc
    rw [map_sum]
    exact sum_congr rfl fun j _ => by rw [neg_mul,AddChar.map_neg_eq_conj]
  rw [he,Complex.norm_conj]

theorem arc_geometric (N : ℕ) (u : ZMod m) :
    ‖arc N u‖ * ‖ZMod.stdAddChar u - 1‖ ≤ 2 := by
  have h : arc N u = ∑ j ∈ range N, (ZMod.stdAddChar u)^j := by
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm,← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [h,← norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,ZMod.stdAddChar_apply,Circle.norm_coe,one_pow,norm_one]
  norm_num

theorem arc_chord (u : ZMod m) (hl : 2*u.val ≤ m) :
    4*(u.val:ℝ)/m ≤ ‖ZMod.stdAddChar u - 1‖ := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hl' : 2*(u.val:ℝ) ≤ m := by exact_mod_cast hl
  let x : ℝ := 2*π*u.val/m
  have he : ZMod.stdAddChar u = Complex.exp (Complex.I * (x : ℂ)) := by
    have ht := ZMod.stdAddChar_coe (N:=m) (u.val:ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_natCast] at ht
    rw [ht]
    apply congrArg Complex.exp
    unfold x
    push_cast
    ring
  have h0 : 0 ≤ x/2 := by unfold x; positivity
  have hu : x/2 ≤ π/2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (div_le_iff₀ hm).mpr (by nlinarith [mul_le_mul_of_nonneg_left hl' pi_pos.le])
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have hh : 4*(u.val:ℝ)/m = 2*(2/π*(x/2)) := by
    unfold x
    have hp := pi_pos
    field_simp
    ring
  rw [hh]
  exact mul_le_mul_of_nonneg_left (Real.mul_le_sin h0 hu) (by norm_num)

theorem arc_small (N : ℕ) (u : ZMod m) (hne : u ≠ 0) (hl : 2*u.val ≤ m) :
    ‖arc N u‖ ≤ (m:ℝ) / u.val := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hp : 0 < (u.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (show u.val ≠ 0 from fun hz => hne (ZMod.val_injective m (by simpa using hz)))
  have h := (mul_le_mul_of_nonneg_left (arc_chord u hl) (norm_nonneg (arc N u))).trans
    (arc_geometric N u)
  rw [← mul_div_assoc,div_le_iff₀ hm] at h
  exact (le_div_iff₀ hp).mpr (by nlinarith)

theorem arc_pair (N : ℕ) (u : ZMod m) (hne : u ≠ 0) :
    ‖arc N u‖ ≤ (m:ℝ)/u.val + (m:ℝ)/(-u).val := by
  by_cases hl : 2*u.val ≤ m
  · exact (arc_small N u hne hl).trans (le_add_of_nonneg_right (by positivity))
  have : NeZero u := ⟨hne⟩
  have hl' : 2*(-u).val ≤ m := by rw [ZMod.val_neg_of_ne_zero]; omega
  rw [← arc_neg N u]
  exact (arc_small N (-u) (neg_ne_zero.mpr hne) hl').trans
    (le_add_of_nonneg_left (by positivity))

#print axioms arc_chord
#print axioms arc_pair
end
end FourSelmer.Conic
