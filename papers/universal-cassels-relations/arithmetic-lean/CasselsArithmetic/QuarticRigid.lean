module

public import CasselsArithmetic.QuarticShape

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section

namespace Quartic
variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {E : WeierstrassCurve F}
  (a : E.a₁ = 0) (b : E.a₃ = 0)
local notation "Pt" => E.toAffine.Point
local notation "NS" => E.toAffine.Nonsingular
set_option maxHeartbeats 1500000

variable [IsAlgClosed F] [E.IsElliptic]

include a b in
theorem rigid {m : Pt → F} (hm : Preserves 0 m) (p : Pt) : m p = m 0 := by
  have aux (r s t d : F) : Form E (fun p => m p * shape E 0 r s t d p) := by
    simpa only [zero_add] using hm _ (of_shape 0 r s t d)
  obtain ⟨u,v,w,e⟩ := aux 1 0 0 0
  obtain ⟨u₁,v₁,w₁,g⟩ := aux 0 0 1 0
  obtain ⟨u₂,v₂,w₂,k⟩ := aux 0 0 0 1
  simp only [shape,sub_zero,zero_mul,one_mul,add_zero,zero_add,mul_zero,mul_one] at e g k
  have ex (x : F) :
      w * (x^3+E.a₂*x^2+E.a₄*x+E.a₆) = u₁+v₁*x ∧
      (u+v*x)*x^2 = u₂+v₂*x+m 0*x^2 := by
    obtain ⟨y,ey⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+E.a₂*x^2+E.a₄*x+E.a₆) zero_lt_two
    have h : NS x y := by
      rw [← equation_iff_nonsingular,equation_iff,a,b]
      linear_combination ey
    have h' : NS x (-y) := by
      rw [← equation_iff_nonsingular,equation_iff,a,b]
      linear_combination ey
    have g₁ := g x y h
    have g₂ := g x (-y) h'
    have k₁ := k x y h
    have k₂ := k x (-y) h'
    rw [e] at g₁ g₂ k₁ k₂
    constructor
    · linear_combination (g₁+g₂)/2 - w*ey
    · linear_combination (k₁+k₂)/2
  have hw : w = 0 := by
    linear_combination ((ex 2).1 - 3*(ex 1).1 + 3*(ex 0).1 - (ex (-1)).1)/6
  have hv : v = 0 := by
    linear_combination ((ex 2).2 - 3*(ex 1).2 + 3*(ex 0).2 - (ex (-1)).2)/6
  have hu : u = m 0 := by
    linear_combination ((ex 1).2 + (ex (-1)).2 - 2*(ex 0).2)/2
  cases p with
  | zero => rfl
  | some x y h => rw [e,hw,hv,hu]; ring

end Quartic
end
end CasselsRelations.Arith
