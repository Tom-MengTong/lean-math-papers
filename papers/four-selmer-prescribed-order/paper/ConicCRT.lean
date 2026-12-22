import UnitCRT
import Mathlib.Logic.Equiv.Prod

/-! Chinese remainder theorem for the two-coordinate transform.
The twist of the additive character is tracked separately from
the two frequencies, which stay fixed as integers. -/
open Finset RML.ExpSum.Weil
namespace FourSelmer.Conic
noncomputable section

abbrev Pair (n : ℕ) := ZMod n × ZMod n

def weight {n : ℕ} [NeZero n] (A b a c : ℤ) (t : ZMod n) (z : Pair n) : ℂ :=
  if z.1^2 - (A:ZMod n)*z.2^2 = (b:ZMod n) then ZMod.stdAddChar (t * ((a:ZMod n)*z.1 + (c:ZMod n)*z.2)) else 0

def boxSum {n : ℕ} [NeZero n] (A b a c : ℤ) (t : ZMod n) : ℂ :=
  ∑ z : Pair n, weight A b a c t z

variable {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]

def left (hc : m.Coprime n) (t : ZMod (m*n)) :=
  (crtLeftCoeff m n : ZMod m) * (ZMod.chineseRemainder hc t).1
def right (hc : m.Coprime n) (t : ZMod (m*n)) :=
  (crtRightCoeff m n : ZMod n) * (ZMod.chineseRemainder hc t).2

def split (hc : m.Coprime n) : Pair (m*n) ≃ Pair m × Pair n :=
  let e := (ZMod.chineseRemainder hc).toEquiv
  (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)

theorem weight_split (hc : m.Coprime n) (A b a c : ℤ) (t : ZMod (m*n)) (z : Pair (m*n)) :
    weight A b a c t z =
      weight A b a c (left hc t) (split hc z).1 *
      weight A b a c (right hc t) (split hc z).2 := by
  let e := ZMod.chineseRemainder hc
  let x := z.1
  let y := z.2
  have he : x^2 - A*y^2 = b ↔
      (e x).1^2 - A*(e y).1^2 = b ∧ (e x).2^2 - A*(e y).2^2 = b := by
    rw [← e.injective.eq_iff]
    simp only [map_sub,map_mul,map_intCast,Prod.ext_iff,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_mul,Prod.snd_mul,
      pow_two,Prod.fst_intCast,Prod.snd_intCast]
  have hs := stdAddChar_mul_eq_crt_zmod hc (t * (a*x+c*y))
  change ZMod.stdAddChar ((crtLeftCoeff m n:ZMod m)*(e _).1) *
      ZMod.stdAddChar ((crtRightCoeff m n:ZMod n)*(e _).2) = _ at hs
  simp only [map_mul,map_add,map_intCast,Prod.fst_add,Prod.snd_add,
    Prod.fst_mul,Prod.snd_mul,Prod.fst_intCast,Prod.snd_intCast,← mul_assoc] at hs
  unfold weight
  change (if x^2 - A*y^2 = b then _ else _) =
    (if (e x).1^2 - A*(e y).1^2 = b then _ else _) *
      (if (e x).2^2 - A*(e y).2^2 = b then _ else _)
  simp only [he]
  by_cases h₁ : (e x).1^2 - A*(e y).1^2 = b
  · by_cases h₂ : (e x).2^2 - A*(e y).2^2 = b
    · rw [ite_eq_left ⟨h₁,h₂⟩,ite_eq_left h₁,ite_eq_left h₂]
      exact hs.symm
    · rw [ite_eq_right (fun h => h₂ h.2),ite_eq_right h₂,mul_zero]
  · rw [ite_eq_right (fun h => h₁ h.1),ite_eq_right h₁,zero_mul]

theorem box_crt (hc : m.Coprime n) (A b a c : ℤ) (t : ZMod (m*n)) :
    boxSum A b a c t =
      boxSum A b a c (left hc t) * boxSum A b a c (right hc t) := by
  unfold boxSum
  rw [sum_mul_sum]
  rw [← Fintype.sum_prod_type' (fun x y =>
    weight A b a c (left hc t) x * weight A b a c (right hc t) y)]
  exact Fintype.sum_equiv (split hc) _ _ (fun z => weight_split hc A b a c t z)

#print axioms box_crt
end
end FourSelmer.Conic
