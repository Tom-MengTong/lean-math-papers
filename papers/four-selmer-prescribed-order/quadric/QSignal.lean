import QColumn
import QZeroTensor
/-! Exact expansion of the class-restricted signal of the norm equation. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
open scoped Classical
variable {l R : ℕ} [NeZero l] [NeZero R]

def address (s : Vec4 R) (x : Pt) : ℂ := if Quad.resid R x = s then 1 else 0
def targetPhase (G : Rect) (β : ℝ) := E (-(β*G.b))

omit [NeZero R] in
lemma point_phase (a : (ZMod l)ˣ) (h : ℤ) (s : ZMod R) (β : ℝ) (x : ℤ) :
    linePoint a h s β x =
      if (x:ZMod R) = s then E ((posZ (a:ZMod l)+β) * h * (x:ℝ)^2) else 0 := by
  rw [linePoint,localTerm]
  split
  · have he := at_num (a:ZMod l) (h*x^2)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_mul,Int.cast_pow,← mul_assoc (a:ZMod l)] at he
    rw [coord,←he,←E_add]
    congr 1
    ring
  rw [zero_mul]

lemma target_shift (G : Rect) (a : (ZMod l)ˣ) (β : ℝ) :
    targetPhase G β * outerConst G a = E ((posZ (a:ZMod l)+β) * -G.b) := by
  have he := at_num (a:ZMod l) (-G.b)
  rw [Int.cast_neg,Int.cast_neg,mul_comm (a:ZMod l)] at he
  rw [targetPhase,outerConst,←he,←E_add]
  congr 1
  ring

omit [NeZero R] in
lemma at_point (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) (x : Pt) :
    targetPhase G β * (outerConst G a * prodPoint G a s β x) =
      E (((G.value x-G.b:ℤ):ℝ) * (posZ (a:ZMod l)+β)) * address s x := by
  rw [←mul_assoc,target_shift]
  simp only [prodPoint,point_phase,←andZero,address,Quad.resid,FourSelmer.NormGrid.plane,Prod.ext_iff]
  by_cases hx : ((x.1.1:ZMod R)=s.1.1 ∧ (x.1.2:ZMod R)=s.1.2) ∧
      (x.2.1:ZMod R)=s.2.1 ∧ (x.2.2:ZMod R)=s.2.2
  · simp only [hx.1.1,hx.1.2,hx.2.1,hx.2.2,true_and,↓reduceIte,mul_one,←E_add]
    congr 1
    unfold Rect.value co
    push_cast
    ring
  simp only [hx,↓reduceIte,mul_zero]

theorem frequency (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) :
    ((R:ℂ)*l)^4 * Farey.signal G (address s) (posZ (a:ZMod l)+β) =
      targetPhase G β * ∑ v, ∑ c, raw G a s v c * arch G β v c := by
  rw [full_column,mul_left_comm,cube_line,Farey.signal]
  congr 1
  simp only [mul_sum,at_point]

#print axioms frequency
end
end FourSelmer.Arc.Expand
