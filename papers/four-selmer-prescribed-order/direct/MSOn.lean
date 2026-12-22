import CVNonzero
import CVPolar
import MSDown
import CVSplice
import TangentRead

/-! One geometric input implies the three block rules, including local
availability. No equalities of arithmetic matrix entries are postulated. -/
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open FourSelmer.Place FourSelmer.Place.Cover FourSelmer.Replace
namespace FourSelmer.Pick
attribute [local instance] Tier.selModule
variable {W : WeierstrassCurve ℚ} {τ : QFinPlaces} {σ : QRealPlace}

abbrev Direct (W : WeierstrassCurve ℚ) (τ : QFinPlaces) (σ : QRealPlace) :=
  Tier.FirstPair W τ (fun _ : Unit => σ)

def SignedOn [W.IsElliptic] [W.IsCharNeTwoNF] (U V : ℚ)
    (D : Direct W τ σ) : Prop :=
  ∀ (x y : Two W τ σ) (a b c : ℚ) (i : Other) (q : ℕ), q ≠ 0 →
    Represents x U V a b c → Represents y U V q (i.second q) (i.third q) →
    ∀ (L : Line b c (U+V)) (R : i.Face U V a b c),
      i.Formula L R q (sgn (D.B.val x y))

variable {d P M : ℚ} [(Family.curve d P M).IsElliptic]
    {D : Direct (Family.curve d P M) τ σ}
    {x y : Two (Family.curve d P M) τ σ} {A q : ℕ}
    (H : SignedOn (2*d*P) (2*d*M) D)
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)

include H hd hp hm hs

theorem SignedOn.first
    (X : Represents x (2*d*P) (2*d*M) A 1 A)
    (Y : Represents y (2*d*P) (2*d*M) q 1 q) :
    PairRule A q (2*d*P+2*d*M) (2*d*P) (sgn (D.B.val x y)) := by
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

theorem SignedOn.second
    (X : Represents x (2*d*P) (2*d*M) A A 1)
    (Y : Represents y (2*d*P) (2*d*M) q q 1) :
    PairRule A q (-(2*d*P+2*d*M)) (-(2*d*M)) (sgn (D.B.val x y)) := by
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

theorem SignedOn.rectangle
    (X : Represents x (2*d*P) (2*d*M) A 1 A)
    (Y : Represents y (2*d*P) (2*d*M) q q 1)
    (a : Point A) (ha : a.N = 2*d*P+2*d*M) :
    MixedTangents a (2*d*M) q (sgn (D.B.val x y)) := by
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

#print axioms SignedOn.first
#print axioms SignedOn.second
#print axioms SignedOn.rectangle
end FourSelmer.Pick
