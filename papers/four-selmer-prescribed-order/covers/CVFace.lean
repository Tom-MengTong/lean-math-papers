import CVReady

/-! Tangents to B r² − C s² = N t² at rational projective points.
The same polar form covers both signs of the norm equation and the
point at infinity used for the rectangular block. -/
noncomputable section
namespace FourSelmer.Place.Cover

structure Line (B C N : ℚ) where
  r : ℚ
  s : ℚ
  t : ℚ
  eqn : B*r^2 - C*s^2 = N*t^2
  proper : r = 0 → s = 0 → t = 0 → False

namespace Line
variable {B C N : ℚ} {A p : ℕ}

def eval [Fact p.Prime] (l : Line B C N) (u v w : ℚ_[p]) : ℚ_[p] :=
  (B:ℚ_[p])*l.r*u - C*l.s*v - N*l.t*w

def forward (a : Point A) (ha : a.N = N) : Line 1 A N where
  r := a.x
  s := a.y
  t := 1
  eqn := by simpa only [one_mul,one_pow,mul_one,Point.N] using ha
  proper _ _ h := one_ne_zero h

def reverse (a : Point A) (ha : a.N = -N) : Line A 1 N where
  r := -a.y
  s := -a.x
  t := -1
  eqn := by unfold Point.N at ha; linear_combination -ha
  proper _ _ h := neg_ne_zero.mpr one_ne_zero h

def diagonal (h : A ≠ 0) (N : ℚ) : Line A A N where
  r := (A:ℚ)⁻¹
  s := (A:ℚ)⁻¹
  t := 0
  eqn := by ring
  proper r _ _ := inv_ne_zero (Nat.cast_ne_zero.mpr h) r

variable [Fact p.Prime]

lemma forward_eval (a : Point A) (ha : a.N = N) (u v w : ℚ_[p]) :
    (forward a ha).eval u v w = a.tangent u v w := by
  simp [eval,forward,Point.tangent,ha]

lemma reverse_eval (a : Point A) (ha : a.N = -N) (u v w : ℚ_[p]) :
    (reverse a ha).eval u v w = a.tangent v u w := by
  simp [eval,reverse,Point.tangent,ha]
  ring

lemma diagonal_eval (h : A ≠ 0) (N : ℚ) (u v w : ℚ_[p]) :
    (diagonal h N).eval u v w = u-v := by
  simp [eval,diagonal,h]

#print axioms forward_eval
#print axioms reverse_eval
#print axioms diagonal_eval
end Line
end FourSelmer.Place.Cover
