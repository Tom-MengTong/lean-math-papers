import CVNonzero
import CVPolar
import MarkedCurve
import CVSplice
import TangentRead

/-! At the matrix stage, one may use a pairing on full Selmer with
the tangent comparison alone. Its radical is immaterial. -/
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open FourSelmer.Flip FourSelmer.Reduction FourSelmer.Place FourSelmer.Place.Cover FourSelmer.Replace
namespace FourSelmer.Pick
attribute [local instance] Tier.selModule
variable {W : WeierstrassCurve ℚ} {τ : QFinPlaces} {σ : QRealPlace}

def Tangent [W.IsElliptic] [W.IsCharNeTwoNF] (U V : ℚ)
    (B : forms F (Two W τ σ)) : Prop :=
  ∀ (x y : Two W τ σ) (a b c : ℚ) (i : Other) (q : ℕ), q ≠ 0 →
    Represents x U V a b c → Represents y U V q (i.second q) (i.third q) →
    ∀ (L : Line b c (U+V)) (R : i.Face U V a b c),
      i.Formula L R q (sgn (B.val x y))

variable {d P M : ℚ} [(Family.curve d P M).IsElliptic]
    {B : forms F (Two (Family.curve d P M) τ σ)}
    {x y : Two (Family.curve d P M) τ σ} {A q : ℕ}
    (H : Tangent (2*d*P) (2*d*M) B)
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)

include H hd hp hm hs

theorem Tangent.first
    (X : Represents x (2*d*P) (2*d*M) A 1 A)
    (Y : Represents y (2*d*P) (2*d*M) q 1 q) :
    PairRule A q (2*d*P+2*d*M) (2*d*P) (sgn (B.val x y)) := by
  intro a c ha hc
  constructor
  · intro p _
    obtain ⟨s⟩ := X.local_all p hd hp hm hs
    simp only [Rat.cast_natCast,Rat.cast_one] at s
    exact ready_W s X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hm) ha hc
  · intro f hf hn h
    apply H x y _ _ _ .z q Y.index X Y (Line.forward a ha) (Line.forward c hc) f hf hn
    intro p _
    obtain ⟨s,r⟩ := h p
    rw [←r]
    exact hit_W ha hc s

theorem Tangent.second
    (X : Represents x (2*d*P) (2*d*M) A A 1)
    (Y : Represents y (2*d*P) (2*d*M) q q 1) :
    PairRule A q (-(2*d*P+2*d*M)) (-(2*d*M)) (sgn (B.val x y)) := by
  intro a c ha hc
  constructor
  · intro p _
    obtain ⟨s⟩ := X.local_all p hd hp hm hs
    simp only [Rat.cast_natCast,Rat.cast_one] at s
    exact ready_Y s X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hp) ha hc
  · intro f hf hn h
    apply H x y _ _ _ .y q Y.index X Y (Line.reverse a ha) (Line.reverse c hc) f hf hn
    intro p _
    obtain ⟨s,r⟩ := h p
    rw [←r]
    exact hit_Y ha hc s

theorem Tangent.rectangle
    (X : Represents x (2*d*P) (2*d*M) A 1 A)
    (Y : Represents y (2*d*P) (2*d*M) q q 1)
    (a : Point A) (ha : a.N = 2*d*P+2*d*M) :
    MixedTangents a (2*d*M) q (sgn (B.val x y)) := by
  constructor
  · intro p _
    obtain ⟨s⟩ := X.local_all p hd hp hm hs
    simp only [Rat.cast_natCast,Rat.cast_one] at s
    exact ready_mixed s X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hm) ha
  · intro f hf hn h
    apply H x y _ _ _ .y q Y.index X Y (Line.forward a ha) (Line.diagonal X.index _) f hf hn
    intro p _
    obtain ⟨s,r⟩ := h p
    rw [←r]
    exact hit_mixed X.index ha s

#print axioms Tangent.first
#print axioms Tangent.second
#print axioms Tangent.rectangle
end FourSelmer.Pick
