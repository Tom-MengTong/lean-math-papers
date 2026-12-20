module

public import CasselsArithmetic.TraceNorm

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

def rowVal (r : Row) {R : Type} [CommRing R] (u : R) := (r.A:R)+u*r.B

def Coords (b : J → Row) (A B : ℤ) : Prop :=
  ∀ {R : Type} [CommRing R] (u : R), u^2 = 5 →
    ∏ i, rowVal (b i) u = A + u*B

theorem coordinates (b : J → Row) : ∃ A B, Coords b A B := by
  suffices t : ∀ S : Finset J, ∃ A B : ℤ, ∀ {R : Type} [CommRing R] (u : R), u^2 = 5 →
      ∏ i ∈ S, rowVal (b i) u = A + u*B from t _
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,fun _ _ => by simp⟩
  | @insert i S h ih =>
    obtain ⟨A,B,t⟩ := ih
    refine ⟨(b i).A*A+5*(b i).B*B,(b i).A*B+(b i).B*A,?_⟩
    intro R _ u e
    rw [Finset.prod_insert h,t _ e,rowVal]
    push_cast
    linear_combination (B:R)*(b i).B*e

theorem abs_norm (r : Row) {R : Type} [CommRing R] {u : R} (h : u^2 = 5) :
    rowVal r u * rowVal r (-u) = (r.N:R) := by
  unfold rowVal Row.N
  push_cast
  linear_combination -(r.B:R)^2*h

theorem Coords.norm {A B : ℤ} (t : Coords b A B) :
    (∏ i, (b i).N) = A^2-5*B^2 := by
  let u := Real.sqrt 5
  have h : u^2 = 5 := Real.sq_sqrt (by norm_num)
  have e : (∏ i, ((b i).N:ℝ)) = (A:ℝ)^2-5*(B:ℝ)^2 := by
    simp only [← abs_norm _ h]
    rw [Finset.prod_mul_distrib,t _ h,t _ ((neg_sq u).trans h)]
    linear_combination -(B:ℝ)^2*h
  exact_mod_cast e

theorem positive_root {r : Row} {d : ℕ} (c : Certified r d) :
    0 < rowVal r (Real.sqrt 5) := by
  let u := Real.sqrt 5
  have hu : u^2 = 5 := Real.sq_sqrt (by norm_num)
  have e : 4 * rowVal r u = (2*(r.x:ℝ)+(u-5)*r.y)^2 + 10*(u-1)*(r.y:ℝ)^2 := by
    unfold rowVal Row.A Row.B
    push_cast
    linear_combination -(r.y:ℝ)^2*hu
  have gt : 1 < u := by
    have := Real.sqrt_nonneg (5:ℝ)
    unfold u at *
    nlinarith
  have nz : (r.N:ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp c.n_ne
  have nz' : rowVal r u ≠ 0 := left_ne_zero_of_mul ((abs_norm r hu) ▸ nz)
  have w : 0 ≤ 10*(u-1)*(r.y:ℝ)^2 := mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr gt.le)) (sq_nonneg _)
  change 0 < rowVal r u
  exact lt_of_le_of_ne (by nlinarith [sq_nonneg (2*(r.x:ℝ)+(u-5)*r.y)]) (Ne.symm nz')

theorem Coords.pos {A B : ℤ} (t : Coords b A B)
    {d : ℕ} (c : ∀ i, Certified (b i) d) {a : ℤ} (j : (∏ i, (b i).N) = a^2)
    (n : a ≠ 0) : 0 < A := by
  have u : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have z : 0 < ∏ i, rowVal (b i) (Real.sqrt 5) :=
    Finset.prod_pos fun i _ => positive_root (c i)
  rw [t _ u] at z
  have h : 0 < (A:ℝ)^2 - 5 * (B:ℝ)^2 := by
    exact_mod_cast (show 0 < A^2-5*B^2 by rw [← t.norm,j]; exact sq_pos_of_ne_zero n)
  have v : 0 < ((A:ℝ)+Real.sqrt 5*B)*(A-Real.sqrt 5*B) := by
    rw [← sq_sub_sq,mul_pow,u];exact h
  have m := pos_of_mul_pos_right v z.le
  exact_mod_cast (show 0 < (A:ℝ) by linarith)

end Trace
end
end CasselsRelations.Arith
