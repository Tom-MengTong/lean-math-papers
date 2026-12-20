module

public import CasselsArithmetic.BitHasseCup

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BitHasse
open Primes CasselsRelations.Frame
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "U" => KummerCoeff ℚ 2
local notation "H" => Z1 G U
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

/-- The two coordinates of an upper triangular, two-dimensional
cocycle. The first coordinate is the invariant quotient. -/
structure Triangle (x : Z1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)) where
  a : Chain ℚ
  b : Chain ℚ
  first : Closed a
  cont : Continuous b
  second : ∀ g h i, b (g*h,i) + b (g,h) = b (h,i) + label x g * a (h,i) + b (g,h*i)

variable {x : Z1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)} (z : Triangle x)
def adjusted (t : G → F) : Chain ℚ := fun p => z.b p - label x p.1 * t p.2
def Solution (z : Triangle x) : Prop :=
  ∃ t : G → F, Continuous t ∧ (∀ g h, t h - t (g*h) + t g = z.a (g,h)) ∧ Exact (adjusted z t)

theorem closed_adjusted {t : G → F} (u : Continuous t)
    (w : ∀ g h, t h - t (g*h) + t g = z.a (g,h)) :
    Closed (adjusted z t) := by
  refine ⟨z.cont.sub (((label_cont x).comp continuous_fst).mul (u.comp continuous_snd)),?_⟩
  intro g h i
  simp only [adjusted,label_mul]
  have v := z.second g h i
  rw [← w] at v
  simp only [mul_sub,mul_add] at v
  rw [add_mul]
  linear_combination v

theorem adjust_exact {t : G → F} (u : Continuous t)
    (w : ∀ g h, t h - t (g*h) + t g = z.a (g,h)) (y : H)
    (s : Exact (fun p => adjusted z t p - cupChain x y p)) : Solution z := by
  refine ⟨t + label y,u.add (label_cont y),fun g h => ?_,?_⟩
  · simp only [Pi.add_apply,label_mul,← w]
    abel
  have e : adjusted z (t+label y) = fun p => adjusted z t p - cupChain x y p := by
    funext p
    simp only [adjusted,cupChain,Pi.add_apply,mul_add,sub_add_eq_sub_sub]
  rwa [e]

theorem split_adjusted {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (e : ∀ s, label x (absoluteGaloisGroupMap ι s) = 0)
    (k : Exact (res ι z.b)) (t : G → F) : Exact (res ι (adjusted z t)) := by
  have i : res ι (adjusted z t) = res ι z.b := by
    funext p
    simp only [res,adjusted,e,zero_mul,sub_zero]
  rwa [i]

end BitHasse
end
end CasselsRelations.Arith
