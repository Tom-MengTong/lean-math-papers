import QuadraticPhase

/-! Unnormalized transform of a conic, with the zero multiplier
removed only for a nonconstant frequency. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def transform (A b a c : ZMod p) :=
  ∑ x : ZMod p, ∑ y : ZMod p,
    if x^2-A*y^2=b then ZMod.stdAddChar (a*x+c*y) else 0

def multiplier (A b a c v : ZMod p) :=
  ∑ x : ZMod p, ∑ y : ZMod p,
    ZMod.stdAddChar ((x^2-A*y^2-b)*v + (a*x+c*y))

theorem detect (A b a c : ZMod p) :
    (p:ℂ) * transform A b a c = ∑ v : ZMod p, multiplier A b a c v := by
  unfold transform multiplier
  rw [mul_sum,sum_comm (f:=fun v x : ZMod p =>
    ∑ y : ZMod p, ZMod.stdAddChar ((x^2-A*y^2-b)*v + (a*x+c*y)))]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,sum_comm (f:=fun v y : ZMod p =>
    ZMod.stdAddChar ((x^2-A*y^2-b)*v + (a*x+c*y)))]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [AddChar.map_add_eq_mul (ZMod.stdAddChar (N:=p)) ((x^2-A*y^2-b)*_) (a*x+c*y)]
  rw [← sum_mul]
  split
  next h =>
    simp [h,AddChar.map_zero_eq_one,ZMod.card]
  next h =>
    have hz : (∑ v : ZMod p, ZMod.stdAddChar ((x^2-A*y^2-b)*v)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (sub_ne_zero.mpr h))
    rw [hz,zero_mul,mul_zero]

theorem zero_multiplier (A b a c : ZMod p) (hne : a ≠ 0 ∨ c ≠ 0) :
    multiplier A b a c 0 = 0 := by
  unfold multiplier
  simp only [mul_zero,zero_add,AddChar.map_add_eq_mul,← mul_sum,← sum_mul]
  rcases hne with ha | hc
  · have h : (∑ x : ZMod p, ZMod.stdAddChar (a*x)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)
    rw [h,zero_mul]
  · have h : (∑ y : ZMod p, ZMod.stdAddChar (c*y)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hc)
    rw [h,mul_zero]

theorem sum_units (f : ZMod p → ℂ) (h : f 0 = 0) :
    ∑ v : ZMod p, f v = ∑ u : (ZMod p)ˣ, f u := by
  have ht : ∑ u : (ZMod p)ˣ, f u = ∑ x : {x : ZMod p // x ≠ 0}, f x.val := by
    apply Fintype.sum_equiv unitsEquivNeZero
    intro x
    rfl
  rw [ht]
  have he : ∑ x : {x : ZMod p // x ≠ 0}, f x.val =
      ∑ x ∈ univ.filter (fun x : ZMod p => x ≠ 0), f x := by
    simpa using (Finset.sum_subtype_eq_sum_filter (s := univ)
      (f := f) (p := fun x => x ≠ 0))
  rw [he,sum_filter]
  exact sum_congr rfl fun v _ => by by_cases hv : v=0 <;> simp [hv,h]

#print axioms detect
#print axioms zero_multiplier
#print axioms sum_units
end
end FourSelmer.Conic
