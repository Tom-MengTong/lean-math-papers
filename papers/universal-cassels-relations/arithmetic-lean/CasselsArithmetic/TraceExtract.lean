module

public import CasselsArithmetic.TraceMask

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

def InField (b : J → Row) (m : ℤ) : Prop :=
  ∃ x y : ℚ, ∀ {K : Type} [Field K] [CharZero K] (u : K), u^2 = 5 →
    (∏ i, rowVal (b i) u) * m = ((x:K)+u*y)^2

variable (s : Data b) {m t : ℤ}

include s in
theorem Data.root {K : Type} [Field K] [CharZero K] {u : K} (h : u^2 = 5)
    (e : s.C * m = t^2) :
    (∏ i, rowVal (b i) u) * m =
    (((s.A:K)+s.a)*(t:K)/(2*s.C) + u*((s.B:K)*t/(2*s.C)))^2 := by
  have nz : (s.C:K) ≠ 0 := by exact_mod_cast s.cp.ne'
  have r : (s.C:K) * m = (t:K)^2 := by exact_mod_cast e
  have v := s.field h
  rw [s.coords _ h] at v ⊢
  field_simp
  linear_combination -(t:K)^2 * v + (4*s.C)*((s.A:K)+u*s.B)*r

include s in
theorem Data.extract (c : ∀ i, Certified (b i) o.d) (w : ∀ i, covered o (b i)) :
    InField b (mask o (H o b)) := by
  obtain ⟨t,e⟩ := s.class_eq c w
  let x : ℚ := ((s.A:ℚ)+s.a)*t/(2*s.C)
  let y : ℚ := (s.B:ℚ)*t/(2*s.C)
  have v {K : Type} [Field K] [CharZero K] (u : K) (h : u^2 = 5) :
      (∏ i, rowVal (b i) u) * ((mask o (H o b):K) * select 5 (parity 5 s.C)) =
      ((x:K)+u*y)^2 := by
    simpa only [x,y, Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_intCast,Rat.cast_ofNat,
      Int.cast_mul] using s.root h e
  by_cases f : parity 5 s.C = 0
  · refine ⟨x,y,?_⟩
    intro K _ _ u h
    simpa [select,f] using v u h
  refine ⟨y,x/5,?_⟩
  intro K _ _ u h
  have k := v u h
  simp [select,f] at k
  simp only [Rat.cast_div,Rat.cast_ofNat]
  field_simp
  linear_combination 5*k + ((y:K)^2*5-(x:K)^2)*h

theorem InField.nec (h : InField b 1) (c : ∀ i, Certified (b i) o.d) (j : I) :
    H o b j = 0 := by
  let _ : Fact (o.p j).Prime := ⟨pr o j⟩
  obtain ⟨x,y,e⟩ := h
  unfold H
  by_cases t : ∃ u : ℤ_[o.p j], u^2 = 5
  · simp only [orient_eq t,side,← Int.cast_sum]
    have q := coe_sq t.choose_spec
    rw [← val_prod (fun i => row_ne (Int.natAbs_ne_zero.mp (c i).n_ne) q)]
    have v := e _ q
    simp only [Int.cast_one,mul_one] at v
    rw [v,sq_even]
  apply Finset.sum_eq_zero
  intro i _
  unfold orient
  rw [dite_eq_left (pr o j)]
  exact dite_eq_right t

theorem middle (c : ∀ i, Certified (b i) o.d) (w : ∀ i, covered o (b i))
    (j : ∃ a : ℤ, (∏ i, (b i).N) = a^2) :
    InField b 1 ↔ ∀ p, H o b p = 0 := by
  refine ⟨fun e => e.nec c,?_⟩
  intro f
  obtain ⟨_,y⟩ := j
  obtain ⟨d⟩ := make c y
  simpa [mask,select,f] using d.extract c w

end Trace
end
end CasselsRelations.Arith
