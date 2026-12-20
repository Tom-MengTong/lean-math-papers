module

public import CasselsArithmetic.QuarticFour
public import CasselsArithmetic.QuarticRigid
public import CasselsArithmetic.QuarticNonzero
public import CasselsArithmetic.QuarticTwo

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quartic
variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {E : WeierstrassCurve F}
  (a : E.a₁ = 0) (b : E.a₃ = 0)
local notation "Pt" => E.toAffine.Point
local notation "NS" => E.toAffine.Nonsingular
set_option maxHeartbeats 1500000

include a b
theorem preserves (U : Pt) (hU : (4:ℕ) • U=0) : Preserves U (weight E U) := by
  rcases U with _|⟨r,s,h⟩
  · exact order_two a b (zero_add 0)
  by_cases hs : s = 0
  · apply order_two a b
    rw [add_eq_zero_iff_eq_neg,Point.neg_some,Point.some.injEq]
    simp [negY,a,b,hs]
  exact order_four a b h hs (fourth hU)

/-- The projective scalar is fixed by its value at the origin. -/
theorem law [IsAlgClosed F] [E.IsElliptic] (x y p : Pt)
    (hx : (4:ℕ) • x = 0) (hy : (4:ℕ) • y = 0) :
    weight E x y * weight E (x+y) p = weight E x (y+p) * weight E y p := by
  have hz : (4:ℕ) • (x+y) = 0 := by rw [smul_add,hx,hy,zero_add]
  have hn : (4:ℕ) • (-(x+y)) = 0 := by rw [smul_neg,hz,neg_zero]
  have ht := combine (preserves a b y hy) (preserves a b x hx)
  rw [add_comm y x] at ht
  have g := combine ht (preserves a b _ hn)
  have k := combine (preserves a b _ hz) (preserves a b _ hn)
  rw [add_neg_cancel] at g k
  have f := rigid a b g p
  have l := rigid a b k p
  rw [origin,one_mul,add_zero,add_zero] at f
  rw [origin,one_mul,add_zero] at l
  apply mul_right_cancel₀ (nonzero a b _ (x+y+p) hn)
  rw [mul_assoc, l, mul_comm (weight E x (y+p)), f]

end Quartic
end
end CasselsRelations.Arith
