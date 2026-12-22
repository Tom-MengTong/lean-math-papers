import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The correction for one coordinate of a lifted quadratic cocycle.
Its differential is the ordered cup: the sign of the norm root on
the first variable, the square-root character on the second. -/
namespace FourSelmer.Bridge
abbrev Bit := ZMod 2
variable {K : Type*} [Field K]

def eps (i : Bit) : K := if i = 0 then 1 else -1

theorem bits (i : Bit) : i = 0 ∨ i = 1 := by revert i; decide
@[simp] theorem eps_zero : eps 0 = (1:K) := ite_eq_left rfl
@[simp] theorem eps_one : eps 1 = (-1:K) := ite_eq_right one_ne_zero

theorem eps_mul (i j : Bit) : eps (i+j) = (eps i:K) * eps j := by
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
    simp [show (1:Bit)+1=0 by decide]

theorem eps_ne (i : Bit) : (eps i:K) ≠ 0 := by unfold eps; split <;> simp

theorem eps_sq (i : Bit) : (eps i:K)^2 = 1 := by unfold eps; split <;> simp

theorem eps_inj [CharZero K] : Function.Injective (eps (K:=K)) := by
  intro i j
  have h : (1:K) ≠ -1 := by
    intro t
    have m : (2:K) = 0 := calc
      _ = 1+1 := one_add_one_eq_two.symm
      _ = -1+1 := congrArg (fun x : K => x+1) t
      _ = 0 := neg_add_cancel (1:K)
    exact two_ne_zero m
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;> simp [h,Ne.symm h]

def branch (k z : K) (i : Bit) := if i = 0 then z else k/z

theorem branch_ne {k z : K} (a : k ≠ 0) (b : z ≠ 0) (i : Bit) :
    branch k z i ≠ 0 := by unfold branch; split; exact b;exact div_ne_zero a b

theorem compose_branch {k z : K} (a : k ≠ 0) (b : z ≠ 0) (i j u v : Bit) :
    branch (eps u*k) (eps v*branch k z i) j =
      eps (v+u*j)*branch k z (i+j) := by
  rcases bits j with rfl|rfl
  · simp [branch]
  have e := eps_ne (K:=K) v
  have h := eps_sq (K:=K) v
  rw [mul_one,eps_mul]
  rcases bits i with rfl|rfl
  · simp only [branch,one_ne_zero,ite_false,ite_true,zero_add]
    field_simp
    rw [h,mul_one]
  · simp only [branch,one_ne_zero,ite_false,ite_true,show (1:Bit)+1=0 by decide]
    field_simp
    rw [h,mul_one]

variable {G : Type*} [Mul G] (f : G → K →+* K)
    (a r c : G → Bit) (k z : K)

theorem sign_differential [CharZero K]
    (hk : k ≠ 0) (hz : z ≠ 0)
    (act : ∀ g h t, f (g*h) t = f g (f h t))
    (add : ∀ g h, a (g*h) = a g + a h)
    (move : ∀ g, f g k = eps (r g)*k)
    (root : ∀ g, f g z = eps (c g)*branch k z (a g))
    (g h : G) : c (g*h) = c h + (c g + r g * a h) := by
  have e : f g (eps (c h)) = eps (c h) := by unfold eps;split <;> simp
  have t : f g (branch k z (a h)) = branch (f g k) (f g z) (a h) := by
    unfold branch;split <;> simp
  have m := root (g*h)
  rw [act,root h,map_mul,e,t,move,root g,compose_branch hk hz,add,←mul_assoc,←eps_mul] at m
  exact eps_inj (mul_right_cancel₀ (branch_ne hk hz _) m.symm)

#print axioms sign_differential
end FourSelmer.Bridge
