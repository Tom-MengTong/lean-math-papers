import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A degenerate quadratic phase on the entire residue ring.
Averaging over a redundant parameter keeps both parities of the conductor together. -/

open Finset
open scoped ComplexConjugate

namespace FourSelmer

variable {N : ℕ} [NeZero N]

/-- A multiplier dividing the modulus has at most that many elements in its kernel. -/
theorem kernel_card_le {k : ℕ} (hk : k ∣ N) :
    #{x : ZMod N | (k : ZMod N) * x = 0} ≤ k := by
  obtain ⟨l, hl⟩ := hk
  have hn : 0 < k * l := hl ▸ NeZero.pos N
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right hn
  have hd : ∀ x : ZMod N, (k : ZMod N) * x = 0 → l ∣ x.val := by
    intro x hx
    have h : N ∣ k * x.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hx
    conv at h => lhs; rw [hl]
    exact Nat.dvd_of_mul_dvd_mul_left hk0 h
  conv_rhs => rw [← card_range k]
  apply card_le_card_of_injOn (fun x : ZMod N => x.val / l)
  · intro x _
    apply mem_range.mpr
    apply Nat.div_lt_of_lt_mul
    rw [mul_comm, ← hl]
    exact x.val_lt
  · intro x hx y hy h
    apply ZMod.val_injective N
    have h' := congrArg (fun t : ℕ => l * t) h
    change l * (x.val / l) = l * (y.val / l) at h'
    rwa [Nat.mul_div_cancel' (hd x (mem_filter.mp hx).2),
      Nat.mul_div_cancel' (hd y (mem_filter.mp hy).2)] at h'

/-- The inner sum in the squared norm, indexed by a fixed difference. -/
private theorem diff_orthogonal (a b c h : ZMod N) (hh : 2 * b * h ≠ 0) :
    (∑ x : ZMod N, ZMod.stdAddChar
      ((c + a * (x+h) + b * (x+h)^2) - (c + a*x + b*x^2))) = 0 := by
  have hz : (∑ x : ZMod N, ZMod.stdAddChar (2*b*h*x)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hh)
  calc
    _ = ZMod.stdAddChar (a*h + b*h^2) *
        ∑ x : ZMod N, ZMod.stdAddChar (2*b*h*x) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = 0 := by rw [hz, mul_zero]

private theorem norm_sq_diff (f : ZMod N → ZMod N) :
    ‖∑ x, ZMod.stdAddChar (f x)‖ ^ 2 =
    ‖∑ h : ZMod N, ∑ x : ZMod N, ZMod.stdAddChar (f (x+h) - f x)‖ := by
  have h : (∑ z, ZMod.stdAddChar (f z)) * conj (∑ x, ZMod.stdAddChar (f x)) =
      ∑ t : ZMod N, ∑ x : ZMod N, ZMod.stdAddChar (f (x+t) - f x) := by
    rw [sum_comm, map_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z => ZMod.stdAddChar (f z)), sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    rfl
  rw [← h, norm_mul, Complex.norm_conj, sq]

/-- Only differences killed by d² survive. This costs a factor d in the norm. -/
theorem quadratic_bound (a b c : ZMod N) (d : ℕ) (hd : d^2 ∣ N) (hb : IsUnit (2*b)) :
    ‖∑ x : ZMod N, ZMod.stdAddChar (c + a*x + (d : ZMod N)^2 * b*x^2)‖ ≤
      (d : ℝ) * Real.sqrt N := by
  let f := fun x : ZMod N => c + a*x + (d : ZMod N)^2 * b*x^2
  let T := fun h : ZMod N => ∑ x : ZMod N, ZMod.stdAddChar (f (x+h) - f x)
  let K := univ.filter fun h : ZMod N => ((d^2 : ℕ) : ZMod N) * h = 0
  have hs : (∑ h : ZMod N, T h) = ∑ h ∈ K, T h := by
    symm
    refine sum_subset (filter_subset _ _) fun h _ hh => ?_
    apply diff_orthogonal
    intro he
    apply hh
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply hb.mul_left_cancel
    rw [Nat.cast_pow, mul_zero]
    convert he using 1
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  change ‖∑ x, ZMod.stdAddChar (f x)‖ ^ 2 ≤ _
  rw [norm_sq_diff]
  change ‖∑ h : ZMod N, T h‖ ≤ _
  rw [hs]
  calc
    _ ≤ ∑ h ∈ K, ‖T h‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ K, (N : ℝ) := by
      refine sum_le_sum fun h _ => le_trans (norm_sum_le _ _) ?_
      simp only [ZMod.stdAddChar_apply, Circle.norm_coe, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, le_refl]
    _ = (K.card : ℝ) * N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ)^2 * N := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast kernel_card_le hd

/-- Translation by r kills the phase when the quadratic coefficient is
annihilated by r but the linear coefficient is not. -/
theorem quadratic_vanish (a b c r : ZMod N) (hb : b * r = 0) (ha : a * r ≠ 0) :
    (∑ x : ZMod N, ZMod.stdAddChar (c + a*x + b*x^2)) = 0 := by
  let F := fun x : ZMod N => ZMod.stdAddChar (c + a*x + b*x^2)
  have he : ZMod.stdAddChar (a*r) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one]
    exact fun h => ha (ZMod.injective_stdAddChar h)
  have ht : ZMod.stdAddChar (a*r) * (∑ x, F x) = ∑ x, F x := by
    calc
      _ = ∑ x, F (x+r) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        unfold F
        rw [← AddChar.map_add_eq_mul]
        congr 1
        linear_combination -(2*x+r)*hb
      _ = _ := Equiv.sum_comp (Equiv.addRight r) F
  exact (mul_eq_zero.mp (show (ZMod.stdAddChar (a*r) - 1) * (∑ x, F x) = 0 by
    rw [sub_mul, ht, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr he)

end FourSelmer
