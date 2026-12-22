import QLocal
/-! CRT for the zero-frequency product. Separate the multiplier
from the four affine arguments. -/
open Finset FourSelmer.NormGrid RML.ExpSum.Weil
namespace FourSelmer.Arc.Expand
noncomputable section
variable {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
def fstUnit (hc : m.Coprime n) (a : (ZMod (m*n))ˣ) := (crt_local_left_isUnit hc a.isUnit).unit
def sndUnit (hc : m.Coprime n) (a : (ZMod (m*n))ˣ) := (crt_local_right_isUnit hc a.isUnit).unit

lemma phase_crt (hc : m.Coprime n) (a : (ZMod (m*n))ˣ) (x : ZMod (m*n)) :
    ZMod.stdAddChar ((a:ZMod (m*n))*x) =
      ZMod.stdAddChar ((fstUnit hc a:ZMod m)*(ZMod.chineseRemainder hc x).1) *
      ZMod.stdAddChar ((sndUnit hc a:ZMod n)*(ZMod.chineseRemainder hc x).2) := by
  rw [←stdAddChar_mul_eq_crt_zmod hc,map_mul (ZMod.chineseRemainder hc),Prod.fst_mul,Prod.snd_mul,←mul_assoc,←mul_assoc]
  rfl

lemma progress_crt (hc : m.Coprime n) (R : ℕ) (h : ℤ) (a : (ZMod (m*n))ˣ) (x : ℤ) :
    progress R h a x = progress R h (fstUnit hc a) x * progress R h (sndUnit hc a) x := by
  let f {l : ℕ} [NeZero l] (b : (ZMod l)ˣ) (z : ZMod l) :=
    coord h b ((x:ZMod l) + (R:ZMod l)*z)
  unfold progress
  rw [sum_mul_sum,←Fintype.sum_prod_type' (fun v w => f (fstUnit hc a) v * f (sndUnit hc a) w)]
  apply Fintype.sum_equiv (ZMod.chineseRemainder hc).toEquiv
  intro z
  dsimp only [f,coord]
  rw [mul_assoc,phase_crt hc]
  simp only [RingEquiv.toEquiv_eq_coe,RingEquiv.coe_toEquiv,map_mul,map_intCast,map_natCast,
    map_add,pow_two,Prod.fst_mul,Prod.snd_mul,Prod.fst_add,Prod.snd_add,Prod.fst_intCast,
    Prod.snd_intCast,Prod.fst_natCast,Prod.snd_natCast,←mul_assoc]

lemma local_crt (hc : m.Coprime n) (G : Rect) (R : ℕ) (a : (ZMod (m*n))ˣ) (x : Pt) :
    localFactor G R a x = localFactor G R (fstUnit hc a) x * localFactor G R (sndUnit hc a) x := by
  have he : outerConst G a = outerConst G (fstUnit hc a) * outerConst G (sndUnit hc a) := by
    unfold outerConst
    rw [mul_comm _ (a:ZMod (m*n)),phase_crt hc]
    simp only [map_neg,map_intCast,Prod.fst_neg,Prod.snd_neg,Prod.fst_intCast,Prod.snd_intCast]
    rw [mul_comm (fstUnit hc a:ZMod m),mul_comm (sndUnit hc a:ZMod n)]
  simp only [localFactor,he,progress_crt hc]
  ring

#print axioms local_crt
end
end FourSelmer.Arc.Expand
