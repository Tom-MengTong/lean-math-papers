import QInterval
/-! Tensor products of four simultaneous pairs of residue sums. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]

def pairF (f g : A → B → ℂ) (v : A × A) (c : B × B) := f v.1 c.1 * g v.2 c.2
def quadF (f g r s : A → B → ℂ) := pairF (pairF f g) (pairF r s)

lemma pairF_sum (f g : A → B → ℂ) :
    (∑ v, ∑ c, pairF f g v c) = (∑ x, ∑ y, f x y) * (∑ u, ∑ w, g u w) := by
  simp only [pairF,Fintype.sum_prod_type]
  rw [sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  rw [sum_mul_sum]

lemma quadF_sum (f g r s : A → B → ℂ) :
    (∑ v, ∑ c, quadF f g r s v c) =
      ((∑ x, ∑ y, f x y) * (∑ x, ∑ y, g x y)) *
      ((∑ x, ∑ y, r x y) * (∑ x, ∑ y, s x y)) := by
  unfold quadF
  rw [pairF_sum,pairF_sum,pairF_sum]

variable {l R : ℕ} [NeZero l] [NeZero R]
def mark (s v : Vec4 R) :=
  let f (x y : ZMod R) := ZMod.stdAddChar (-y*x)
  quadF f f f f s v

omit [NeZero l] in
lemma mark_norm (s v : Vec4 R) : ‖mark s v‖ = 1 := by
  simp [mark,quadF,pairF,ZMod.stdAddChar_apply,Circle.norm_coe]

def outerConst (G : Rect) (a : (ZMod l)ˣ) := ZMod.stdAddChar (-(G.b:ZMod l)*(a:ZMod l))
def raw (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (v : Vec4 R) (c : Vec4 l) :=
  mark s v * Residue.transform G c a

lemma raw_eq (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (v : Vec4 R) (c : Vec4 l) :
    raw G a s v c = outerConst G a * quadF
      (slot (co G).1.1 a s.1.1) (slot (co G).1.2 a s.1.2)
      (slot (co G).2.1 a s.2.1) (slot (co G).2.2 a s.2.2) v c := by
  simp only [raw,outerConst,mark,Residue.transform,Residue.lift,Residue.entry,Residue.fourGauss,
    Residue.pair,quadF,pairF,slot,Int.cast_zero,zero_mul,one_mul,add_zero]
  ring

#print axioms raw_eq
end
end FourSelmer.Arc.Expand
