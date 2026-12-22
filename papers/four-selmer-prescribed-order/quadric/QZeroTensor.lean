import QProduct
import QIndex
/-! Isolate the entire joint zero frequency. This includes coincidences
at nonzero characters of both rings. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
open scoped Classical
variable {l R : ℕ} [NeZero l] [NeZero R]

def zeroSlot (h : ℤ) (a : (ZMod l)ˣ) (s v : ZMod R) (c : ZMod l) :=
  if freq v c = 0 then slot h a s v c else 0

def flatWave (G : Rect) (β : ℝ) :=
  (cutWave G.P G.cuts.1.1 (co G).1.1 β 0 * cutWave G.P G.cuts.1.2 (co G).1.2 β 0) *
  (cutWave G.P G.cuts.2.1 (co G).2.1 β 0 * cutWave G.P G.cuts.2.2 (co G).2.2 β 0)

def atZero (G : Rect) (a : (ZMod l)ˣ) (s v : Vec4 R) (c : Vec4 l) (β : ℝ) : ℂ :=
  if ground v c then raw G a s v c * arch G β v c else 0

def localFactor (G : Rect) (R : ℕ) (a : (ZMod l)ˣ) (x : Pt) :=
  outerConst G a * ((progress R (co G).1.1 a x.1.1 * progress R (co G).1.2 a x.1.2) *
  (progress R (co G).2.1 a x.2.1 * progress R (co G).2.2 a x.2.2))

lemma zs (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) :
    (∑ v, ∑ c, zeroSlot h a s v c) = progress R h a s.val := zero_line _ _ _

lemma andZero (u v : Prop) [Decidable u] [Decidable v] (x y : ℂ) :
    (if u ∧ v then x*y else 0) = (if u then x else 0) * (if v then y else 0) := by
  by_cases hu : u <;> by_cases hv : v <;> simp [hu,hv]

lemma split_zero (G : Rect) (a : (ZMod l)ˣ) (s v : Vec4 R) (c : Vec4 l) (β : ℝ) :
    atZero G a s v c β = (flatWave G β * outerConst G a) * quadF
      (zeroSlot (co G).1.1 a s.1.1) (zeroSlot (co G).1.2 a s.1.2)
      (zeroSlot (co G).2.1 a s.2.1) (zeroSlot (co G).2.2 a s.2.2) v c := by
  unfold atZero
  rw [raw_eq]
  simp only [ground,quadF,pairF,zeroSlot,←andZero]
  split
  · next hp =>
      simp only [arch,flatWave,hp.1.1,hp.1.2,hp.2.1,hp.2.2,true_and,↓reduceIte]
      ring
  · next hp => simp only [hp,↓reduceIte,mul_zero]

theorem flat (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) :
    (∑ v, ∑ c, atZero G a s v c β) =
      flatWave G β * localFactor G R a (Residue.lift s) := by
  simp only [split_zero,←mul_sum,quadF_sum,zs,localFactor,Residue.lift,mul_assoc]

#print axioms flat
end
end FourSelmer.Arc.Expand
