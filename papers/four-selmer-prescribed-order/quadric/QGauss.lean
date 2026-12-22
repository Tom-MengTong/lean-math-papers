import QFour
import ConicInversion
/-! Degenerate local Gauss sums. Keep only the coefficient loss,
independently of the factorization and parity of the modulus. -/
open Finset Real
open scoped ComplexConjugate
namespace FourSelmer.Arc.Residue
noncomputable section
variable {m D : ℕ} [NeZero m]

def atom (r : ZMod m) (a : (ZMod m)ˣ) (h c : ℤ) : ℂ :=
  ∑ x : ZMod m, ZMod.stdAddChar (r * ((a:ZMod m)*(h:ZMod m)*x^2 + (c:ZMod m)*x))

lemma norm_diff (f : ZMod m → ZMod m) :
    ‖∑ x, ZMod.stdAddChar (f x)‖ ^ 2 =
      ‖∑ t : ZMod m, ∑ x : ZMod m, ZMod.stdAddChar (f (x+t) - f x)‖ := by
  have h : (∑ z, ZMod.stdAddChar (f z)) * conj (∑ x, ZMod.stdAddChar (f x)) =
      ∑ t : ZMod m, ∑ x : ZMod m, ZMod.stdAddChar (f (x+t) - f x) := by
    rw [sum_comm,map_sum,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [←Equiv.sum_comp (Equiv.addLeft x) (fun z => ZMod.stdAddChar (f z)),sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]; rfl
  rw [←h,norm_mul,Complex.norm_conj,sq]

lemma degenerate (h : ℤ) (hn : h ≠ 0) :
    #{t : ZMod m | (h:ZMod m) * t = 0} ≤ h.natAbs := by
  let k := Nat.gcd h.natAbs m
  have ht : ∀ t : ZMod m, (h:ZMod m)*t=0 → (k:ZMod m)*t=0 := by
    intro t h₀
    have hd : (h.natAbs:ZMod m)*t = 0 := by
      rcases le_total 0 h with hh|hh
      · rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hh,h₀]
      · rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos hh,Int.cast_neg,neg_mul,h₀,neg_zero]
    have he := congrArg (fun z : ℤ => (z:ZMod m)) (Nat.gcd_eq_gcd_ab h.natAbs m)
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_self,zero_mul,add_zero] at he
    rw [show (k:ZMod m) = _ from he,mul_right_comm,hd,zero_mul]
  have hs : ({t : ZMod m | (h:ZMod m) * t = 0} : Finset (ZMod m)) ⊆ ({t : ZMod m | (k:ZMod m)*t = 0} : Finset (ZMod m)) := by
    intro t ht'
    exact mem_filter.mpr ⟨mem_univ _,ht t (mem_filter.mp ht').2⟩
  exact (card_le_card hs).trans ((kernel_card_le (Nat.gcd_dvd_right _ _)).trans
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Nat.gcd_dvd_left _ _)))

theorem atom_le {r : ZMod m} (hr : IsUnit r) (a : (ZMod m)ˣ) {h : ℤ}
    (hh : coeff h D) (c : ℤ) :
    ‖atom r a h c‖ ≤ √((2:ℝ) * D * m) := by
  let f (x : ZMod m) := r * ((a:ZMod m)*(h:ZMod m)*x^2+(c:ZMod m)*x)
  let s := univ.filter fun t : ZMod m => (((2*h:ℤ):ZMod m)*t=0)
  have hz : h ≠ 0 := Int.natAbs_pos.mp hh.1
  have hsz : s.card ≤ 2*D := by
    apply (degenerate (m:=m) (2*h) (by exact mul_ne_zero (by norm_num) hz)).trans
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ hh.2
  have hvan (t : ZMod m) (ht : t ∉ s) :
      ∑ x : ZMod m, ZMod.stdAddChar (f (x+t)-f x) = 0 := by
    have hu : r * (a:ZMod m) * (((2*h:ℤ):ZMod m)*t) ≠ 0 := by
      intro he
      apply ht
      exact mem_filter.mpr ⟨mem_univ _,(hr.mul a.isUnit).mul_right_eq_zero.mp he⟩
    have ho : (∑ x : ZMod m, ZMod.stdAddChar (r*(a:ZMod m)*(((2*h:ℤ):ZMod m)*t)*x)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hu)
    rw [←mul_zero (ZMod.stdAddChar (f t)),←ho,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [←AddChar.map_add_eq_mul]
    congr 1
    unfold f
    push_cast
    ring
  apply le_sqrt_of_sq_le
  rw [atom,norm_diff,←sum_subset (subset_univ s) (fun t _ ht => hvan t ht)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ s, (m:ℝ) := by
      refine sum_le_sum fun t _ => (norm_sum_le _ _).trans ?_
      simp only [ZMod.stdAddChar_apply,Circle.norm_coe,sum_const,card_univ,
        ZMod.card,nsmul_eq_mul,mul_one,le_refl]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsz) (by positivity)

#print axioms atom_le
end
end FourSelmer.Arc.Residue
