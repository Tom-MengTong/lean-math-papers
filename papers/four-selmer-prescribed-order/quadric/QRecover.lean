import QAverage
/-! Fourier inversion for the literal coordinate of the box. The
moduli need not be coprime and both are allowed to be one. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {l R : ℕ} [NeZero l] [NeZero R]
def coord (h : ℤ) (a : (ZMod l)ˣ) (x : ZMod l) :=
  ZMod.stdAddChar ((a:ZMod l) * (h:ZMod l) * x^2)

def slot (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) (v : ZMod R) (c : ZMod l) :=
  ZMod.stdAddChar (-v*s) * Residue.atom 1 a h c.val

lemma at_num (q : ZMod l) (x : ℤ) :
    E (posZ q * x) = ZMod.stdAddChar (q * (x:ZMod l)) := by
  have ht := E_mod (m:=l) ((q.val:ℤ)*x)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [←ht,posZ,div_mul_eq_mul_div]

lemma eval_freq (v : ZMod R) (c : ZMod l) (x : ℤ) :
    E (freq v c * x) = ZMod.stdAddChar (v*(x:ZMod R)) * ZMod.stdAddChar (c * -(x:ZMod l)) := by
  rw [freq,sub_mul,sub_eq_add_neg,E_add,at_num,←mul_neg,←Int.cast_neg,at_num,Int.cast_neg]

lemma arc_eval (h : ℤ) (a : (ZMod l)ˣ) (x : ZMod l) :
    (∑ c : ZMod l, Residue.atom 1 a h c.val * ZMod.stdAddChar (c * -x)) =
    (l:ℂ) * coord h a x := by
  simp only [Residue.atom,one_mul,Int.cast_natCast,ZMod.natCast_zmod_val,sum_mul]
  rw [sum_comm]
  have he (y : ZMod l) : (∑ c : ZMod l, ZMod.stdAddChar ((a:ZMod l)*(h:ZMod l)*y^2+c*y) *
      ZMod.stdAddChar (c * -x)) = coord h a y * (if y=x then (l:ℂ) else 0) := by
    have hd := Conic.line_orthogonal (y-x)
    simp only [sub_eq_zero] at hd
    rw [←hd,mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [coord,←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [he]
  simp [mul_comm (l:ℂ)]

lemma row_eval (s x : ZMod R) :
    (∑ v : ZMod R, ZMod.stdAddChar (-v*s) * ZMod.stdAddChar (v*x)) =
    if x=s then (R:ℂ) else 0 := by
  have he := Conic.line_orthogonal (x-s)
  simp only [sub_eq_zero] at he
  rw [←he]
  refine sum_congr rfl fun v _ => ?_
  rw [←AddChar.map_add_eq_mul]
  congr 1
  ring

def localTerm (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) (x : ℤ) :=
  if (x:ZMod R) = s then coord h a x else 0

lemma recover (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) (x : ℤ) :
    (∑ v : ZMod R, ∑ c : ZMod l, slot h a s v c * E (freq v c * x)) =
      ((R:ℂ) * (l:ℂ)) * localTerm h a s x := by
  simp only [slot,eval_freq,mul_mul_mul_comm (ZMod.stdAddChar _) (Residue.atom _ _ _ _),
    ←mul_sum,←sum_mul]
  rw [arc_eval,row_eval,localTerm]
  split <;> ring

#print axioms recover
end
end FourSelmer.Arc.Expand
