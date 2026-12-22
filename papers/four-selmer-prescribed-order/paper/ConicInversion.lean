import ConicSquarefree

/-! Fourier inversion with a unit change of frequency. This permits
completion of progressions without changing their frequency content. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {m : ℕ} [NeZero m]

def dot (w z : Pair m) : ZMod m := w.1*z.1 + w.2*z.2
def psi (A b : ℤ) (z : Pair m) : ℂ :=
  if z.1^2-(A:ZMod m)*z.2^2 = (b:ZMod m) then 1 else 0
def coeff (A b : ℤ) (t : ZMod m) (w : Pair m) : ℂ :=
  boxSum A b w.1.val w.2.val t

theorem expand_coeff (A b : ℤ) (t : ZMod m) (w : Pair m) :
    coeff A b t w = ∑ z : Pair m, psi A b z * ZMod.stdAddChar (t * dot w z) := by
  unfold coeff boxSum
  refine sum_congr rfl fun z _ => ?_
  simp only [weight,psi,dot,Int.cast_natCast,ZMod.natCast_zmod_val]
  split <;> simp

theorem line_orthogonal (x : ZMod m) :
    (∑ a : ZMod m, ZMod.stdAddChar (x*a)) = if x=0 then (m:ℂ) else 0 := by
  split
  next h => simp [h,AddChar.map_zero_eq_one,ZMod.card]
  next h => exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m h)

theorem pair_orthogonal {t : ZMod m} (ht : IsUnit t) (z : Pair m) :
    (∑ w : Pair m, ZMod.stdAddChar (t * dot w z)) =
      if z = 0 then (m:ℂ)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  have hx (a c : ZMod m) : t * dot (a,c) z = t*z.1*a + t*z.2*c := by
    unfold dot; dsimp; ring
  simp only [hx,AddChar.map_add_eq_mul,← mul_sum,← sum_mul,line_orthogonal,ht.mul_right_eq_zero]
  rcases z with ⟨x,y⟩
  by_cases h : x = 0 <;> by_cases k : y = 0 <;> simp [Prod.ext_iff,h,k,pow_two]

theorem invert (A b : ℤ) {t : ZMod m} (ht : IsUnit t) (x : Pair m) :
    (∑ w : Pair m, coeff A b t w * ZMod.stdAddChar (-(t * dot w x))) =
      (m:ℂ)^2 * psi A b x := by
  simp_rw [expand_coeff,sum_mul,mul_assoc,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  have he (z w : Pair m) : t * dot w z + -(t * dot w x) = t * dot w (z-x) := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub]
    ring
  simp_rw [he,← mul_sum,pair_orthogonal ht,sub_eq_zero]
  simp [mul_comm]

#print axioms pair_orthogonal
#print axioms invert
end
end FourSelmer.Conic
