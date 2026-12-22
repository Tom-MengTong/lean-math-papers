import QProduct
/-! Factorization of the uncut four-coordinate transform. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {l R : ℕ} [NeZero l] [NeZero R]

def column (P n : ℕ) (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) (β : ℝ)
    (v : ZMod R) (c : ZMod l) :=
  slot h a s v c * cutWave P n h β (freq v c)
lemma column_sum (P n : ℕ) (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) (β : ℝ) :
    (∑ v, ∑ c, column P n h a s β v c) = ((R:ℂ)*l) * line P n h a s β :=
  normalize_line _ _ _ _ _ _

def lineProduct (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) :=
  (line G.P G.cuts.1.1 (co G).1.1 a s.1.1 β * line G.P G.cuts.1.2 (co G).1.2 a s.1.2 β) *
  (line G.P G.cuts.2.1 (co G).2.1 a s.2.1 β * line G.P G.cuts.2.2 (co G).2.2 a s.2.2 β)

lemma column_factor (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) (v : Vec4 R) (c : Vec4 l) :
    raw G a s v c * arch G β v c = outerConst G a * quadF
      (column G.P G.cuts.1.1 (co G).1.1 a s.1.1 β) (column G.P G.cuts.1.2 (co G).1.2 a s.1.2 β)
      (column G.P G.cuts.2.1 (co G).2.1 a s.2.1 β) (column G.P G.cuts.2.2 (co G).2.2 a s.2.2 β) v c := by
  rw [raw_eq]
  unfold quadF pairF column arch
  ring

lemma full_column (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) :
    (∑ v, ∑ c, raw G a s v c * arch G β v c) =
      ((R:ℂ)*l)^4 * (outerConst G a * lineProduct G a s β) := by
  simp only [column_factor,←mul_sum,quadF_sum,column_sum,lineProduct]
  ring

def linePoint (a : (ZMod l)ˣ) (h : ℤ) (s : ZMod R) (β : ℝ) (x : ℤ) :=
  localTerm h a s x * E (β*h*(x:ℝ)^2)

def prodPoint (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) (x : Pt) :=
  (linePoint a (co G).1.1 s.1.1 β x.1.1 * linePoint a (co G).1.2 s.1.2 β x.1.2) *
  (linePoint a (co G).2.1 s.2.1 β x.2.1 * linePoint a (co G).2.2 s.2.2 β x.2.2)

omit [NeZero R] in
lemma cube_line (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) :
    lineProduct G a s β = ∑ x ∈ G.cube, prodPoint G a s β x := by
  unfold Rect.cube
  simp only [prodPoint,lineProduct,line,linePoint,sum_product,sum_mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

#print axioms full_column
end
end FourSelmer.Arc.Expand
