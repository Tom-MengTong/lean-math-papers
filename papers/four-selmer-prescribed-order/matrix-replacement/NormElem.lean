import SplitSymbol

/-! Rational norm points, rational multiplication, and the actual tangent
in the retained coordinates. A sign on the norm argument is allowed. -/
open Finset FourSelmer.Short FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section

structure Point (A : ℕ) where
  x : ℚ
  y : ℚ
  nz : x^2 - (A:ℚ)*y^2 ≠ 0

namespace Point
variable {A U p : ℕ}
def N (a : Point A) : ℚ := a.x^2 - (A:ℚ)*a.y^2
def one (A : ℕ) : Point A := ⟨1,0,by norm_num⟩
lemma N_ne (a : Point A) : a.N ≠ 0 := a.nz
@[simp] lemma N_one : (one A).N = 1 := by simp [one,N]

def mul (a b : Point A) : Point A :=
  ⟨a.x*b.x + A*a.y*b.y, a.x*b.y + a.y*b.x, by
    convert mul_ne_zero a.nz b.nz using 1
    ring⟩
@[simp] lemma N_mul (a b : Point A) : (a.mul b).N = a.N * b.N := by
  unfold N mul; dsimp; ring

variable [Fact p.Prime]
def val (a : Point A) (r : ℚ_[p]) := (a.x:ℚ_[p]) + r*a.y
def tangent (a : Point A) (u v t : ℚ_[p]) :=
  (a.x:ℚ_[p])*u - A*a.y*v - a.N*t

lemma val_mul (a b : Point A) {r : ℚ_[p]} (hr : r^2 = A) :
    (a.mul b).val r = a.val r * b.val r := by
  simp only [mul,val]; push_cast; rw [←hr]; ring

lemma val_norm (a : Point A) {r : ℚ_[p]} (hr : r^2 = A) :
    a.val r * a.val (-r) = (a.N:ℚ_[p]) := by
  unfold val N; push_cast; rw [← hr]; ring

lemma val_ne (a : Point A) {r : ℚ_[p]} (hr : r^2 = A) : a.val r ≠ 0 := by
  refine left_ne_zero_of_mul (b:=a.val (-r)) ?_
  rw [val_norm a hr]
  exact_mod_cast a.N_ne

lemma tangent_at (a : Point A) {r : ℚ_[p]} (hr : r^2 = A) :
    a.tangent (-r) 1 0 = -r * a.val r := by
  unfold tangent val; rw [←hr]; ring

lemma tangent_identity (a : Point A) {u v : ℚ_[p]}
    (h : u^2 - A*v^2 = a.N) :
    a.tangent u v 1 ^ 2 - A*((a.y:ℚ_[p])*u - a.x*v)^2 =
      -2 * a.N * a.tangent u v 1 := by
  have ht : (a.N:ℚ_[p]) = (a.x:ℚ_[p])^2 - A*(a.y:ℚ_[p])^2 := by
    unfold N; push_cast; rfl
  unfold tangent
  linear_combination (a.x^2 - A*a.y^2 : ℚ_[p]) * h - (a.N:ℚ_[p]) * ht

#print axioms tangent_identity
end Point
end
end FourSelmer.Place
