module

public import CasselsArithmetic.Models
import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Nonzero abscissae on the quadratic factors. We use 4N in the
source root instead of 4|N|. This only chooses one of the two roots. -/
namespace CasselsRelations.Arith
noncomputable section
variable {K : Type} [Field K] [CharZero K] (r : Row) (D : ℕ) (g : K)

def sourceX : K := (-(coeffA r D : K) + 4*g*(r.N : K)*D)/2
def targetX : K := (coeffA r D : K) + 2*g*(r.W : K)^2*D

omit [CharZero K] in
theorem row_identity : (r.W : K)^2 =
    (r.A : K)^2 + 10*r.A*r.B + 5*(r.B : K)^2 := by
  simp only [Row.W,Row.A,Row.B]
  push_cast
  ring

theorem source_factor (hg : g^2 = 5) :
    sourceX r D g = -(D : K)*(10+2*g) *
      (((3-g)*(r.A : K) + (5+g)*(r.B : K))/4)^2 := by
  simp only [sourceX,coeffA,Row.a,Row.N]
  push_cast
  linear_combination ((D : K)*(r.A-r.B)*(r.A*g-r.A-r.B*g-15*r.B)/8)*hg

theorem target_factor (hg : g^2 = 5) :
    targetX r D g = (D : K)*(10+2*g)*((r.A : K)+g*r.B)^2 := by
  rw [targetX,row_identity]
  simp only [coeffA,Row.a]
  push_cast
  linear_combination (-2*(D : K)*r.B*(2*r.A+r.B*g+5*r.B))*hg

theorem source_root (hg : g^2 = 5) :
    (sourceX r D g)^2 + (coeffA r D : K)*sourceX r D g + (coeffB r D : K) = 0 := by
  have id := congrArg (fun u : ℚ => (u : K)) (norm_relation r D)
  have abs : ((r.N.natAbs : K))^2 = (r.N : K)^2 := by
    have e := congrArg (fun z : ℤ => (z : K))
      (show (r.N.natAbs : ℤ)^2 = r.N^2 by rw [Int.natCast_natAbs,sq_abs])
    simpa only [Int.cast_pow,Int.cast_natCast] using e
  unfold coeffT at id
  push_cast at id
  rw [mul_pow,abs] at id
  unfold sourceX
  linear_combination -id/4 + (4*(r.N : K)^2*(D : K)^2)*hg

theorem target_root (hg : g^2 = 5) :
    (targetX r D g)^2 + ((-2*coeffA r D : ℚ) : K)*targetX r D g + (coeffT r D : K) = 0 := by
  rw [← norm_relation]
  unfold targetX coeffB
  push_cast
  linear_combination (4*(r.W : K)^4*(D : K)^2)*hg

omit [CharZero K] in
theorem quadratic_ne {u v x : K} (hv : v ≠ 0) (hx : x^2 + u*x + v = 0) : x ≠ 0 := by
  rintro rfl
  exact hv (by simpa using hx)

variable {r D g}
theorem Good.roots_ne (h : Good r D) (hg : g^2 = 5) :
    sourceX r D g ≠ 0 ∧ targetX r D g ≠ 0 := by
  have nt : coeffT r D ≠ 0 := (norm_relation r D) ▸ h.nonzero.2
  exact ⟨quadratic_ne (by exact_mod_cast h.nonzero.1) (source_root r D g hg),
         quadratic_ne (by exact_mod_cast nt) (target_root r D g hg)⟩
end
end CasselsRelations.Arith
