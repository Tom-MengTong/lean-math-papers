import ShortBranch
import Mathlib.Data.Nat.Factorization.Basic

/-! Four polar expressions on the same ternary conic. Multiplying
the first by each of its three companions gives a square times a
known coefficient. -/
namespace FourSelmer.Short
variable {A U : ℕ} {d d' : Local A U} (a : Reduced d) (b : Reduced d') (s : ℤ)

namespace Polar
def X : ℤ := a.x*b.x
def Y : ℤ := (A:ℤ)*a.y*b.y
def Z : ℤ := (U:ℤ)*a.z*(s*b.z)
def L := X a b - Y a b - Z a b s
def M := X a b - Y a b + Z a b s
def N := X a b + Y a b - Z a b s
def R := X a b + Y a b + Z a b s

lemma signed (hs : s^2 = 1) :
    b.x^2 = (A:ℤ)*b.y^2 + (U:ℤ)*(s*b.z)^2 := by
  rw [mul_pow,hs,one_mul]
  linarith [b.eq]

theorem LM (hs : s^2 = 1) :
    L a b s * M a b s = (A:ℤ)*(a.x*b.y-a.y*b.x)^2 := by
  have h : (Z a b s)^2 = (a.x^2-(A:ℤ)*a.y^2)*(b.x^2-(A:ℤ)*b.y^2) := by
    rw [a.eq,b.eq,Z,mul_pow,mul_pow,mul_pow,hs]
    ring
  rw [mul_comm,L,M,←sq_sub_sq (X a b - Y a b) (Z a b s),h]
  unfold X Y
  ring

theorem LN (hs : s^2 = 1) :
    L a b s * N a b s = (U:ℤ)*(a.x*(s*b.z)-(a.z:ℤ)*b.x)^2 := by
  have h : (Y a b)^2 = (a.x^2-(U:ℤ)*a.z^2)*(b.x^2-(U:ℤ)*(s*b.z)^2) := by
    rw [show a.x^2-(U:ℤ)*a.z^2 = (A:ℤ)*a.y^2 by linarith [a.eq],
      show b.x^2-(U:ℤ)*(s*b.z)^2 = (A:ℤ)*b.y^2 by linarith [signed b s hs],Y]
    ring
  have h1 : L a b s * N a b s = (X a b-Z a b s)^2-(Y a b)^2 := by unfold L N; ring
  rw [h1,h]
  unfold X Z
  ring

theorem LR (hs : s^2 = 1) :
    L a b s * R a b s = (A:ℤ)*U*(a.y*(s*b.z)-(a.z:ℤ)*b.y)^2 := by
  have h1 : L a b s * R a b s = (X a b)^2-(Y a b+Z a b s)^2 := by unfold L R; ring
  rw [h1,X,mul_pow,signed b s hs,show a.x^2 = (A:ℤ)*a.y^2+(U:ℤ)*a.z^2 by linarith [a.eq]]
  unfold Y Z
  ring

def ord (p : ℕ) (x : ℤ) := x.natAbs.factorization p

lemma ord0 {p : ℕ} {x : ℤ} (hx : (x:ZMod p) ≠ 0) : ord p x = 0 :=
  Nat.factorization_eq_zero_of_not_dvd
    (fun hd => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd)))

theorem via {p n : ℕ} {u v w : ℤ} (hu : u ≠ 0) (hv : (v:ZMod p) ≠ 0)
    (he : u*v = (n:ℤ)*w^2) : ord p u = n.factorization p + 2*ord p w := by
  have hv' : v ≠ 0 := fun h => hv (by rw [h,Int.cast_zero])
  have ht := congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  have ht' := (mul_ne_zero (Int.natAbs_ne_zero.mpr hu) (Int.natAbs_ne_zero.mpr hv'))
  rw [ht] at ht'
  have hc := congrArg (fun m : ℕ => m.factorization p) ht
  rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hu) (Int.natAbs_ne_zero.mpr hv'),
    Nat.factorization_mul (left_ne_zero_of_mul ht') (right_ne_zero_of_mul ht'),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hc
  change ord p u + ord p v = _ at hc
  rwa [ord0 hv,add_zero] at hc

#print axioms LM
#print axioms LN
#print axioms LR
#print axioms via
end Polar
end FourSelmer.Short
