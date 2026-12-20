module

public import CasselsArithmetic.Models
public import TauCeti.NumberTheory.LocalField.Padic

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti
namespace Geometric
variable (r : Row) (D : ℕ)
def b : ℤ := 5 * r.W ^ 4
def c : ℤ := 5 * (4 * (r.N.natAbs : ℤ)) ^ 2
def top : ℤ := (16 * (4 * r.a ^ 2 - 3 * c r)) ^ 3
def bot : ℤ := 256 * (c r) ^ 2 * b r

theorem relation : r.a ^ 2 - 4 * b r = c r := by
  have h := norm_relation r 1
  simp only [coeffA,coeffB,coeffT,Nat.cast_one,one_pow,mul_one] at h
  unfold b c
  apply Int.cast_injective (α:=ℚ)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  exact h

theorem disc : (target r D).Δ = (bot r : ℚ) * D ^ 6 := by
  rw [target_delta]
  unfold bot b c coeffB coeffT
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem cubic : (target r D).c₄ ^ 3 = (top r : ℚ) * D ^ 6 := by
  simp only [target,model,c₄,b₂,b₄,top,c,coeffA,coeffT]
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem ratio (h : Good r D) [(target r D).IsElliptic] :
    (bot r : ℚ) * (target r D).j = top r := by
  have nd : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.d)
  have ne : (target r D).Δ ≠ 0 := (target r D).isUnit_Δ.ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 6 nd)
  rw [← mul_assoc,mul_comm _ (bot r : ℚ),← disc,j_eq,← mul_assoc,mul_inv_cancel₀ ne,
      one_mul,cubic,mul_comm]

end Geometric
end
end CasselsRelations.Arith
