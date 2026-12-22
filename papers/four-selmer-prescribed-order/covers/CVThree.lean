import CVNonzero
import CVPolar
import CVSplice
import TangentRead

/-! One geometric input implies the three block rules, including local
availability. No equalities of arithmetic matrix entries are postulated. -/
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open FourSelmer.Place FourSelmer.Place.Cover
namespace FourSelmer.Pick
variable {d P M : ℚ} {τ : QFinPlaces} {σ : QRealPlace}
    {T : Type} [AddCommGroup T] [(Family.curve d P M).IsElliptic]
    {D : ShaForm (Family.curve d P M) τ σ T}
    {x y : Two (Family.curve d P M) τ σ} {A q : ℕ}
    (H : CasselsOn (2*d*P) (2*d*M) D)
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)

include H hd hp hm hs

theorem CasselsOn.first
    (X : Represents x (2*d*P) (2*d*M) A 1 A)
    (Y : Represents y (2*d*P) (2*d*M) q 1 q) :
    PairRule A q (2*d*P+2*d*M) (2*d*P) (signedPair D x y) := by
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

theorem CasselsOn.second
    (X : Represents x (2*d*P) (2*d*M) A A 1)
    (Y : Represents y (2*d*P) (2*d*M) q q 1) :
    PairRule A q (-(2*d*P+2*d*M)) (-(2*d*M)) (signedPair D x y) := by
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

theorem CasselsOn.rectangle
    (X : Represents x (2*d*P) (2*d*M) A 1 A)
    (Y : Represents y (2*d*P) (2*d*M) q q 1)
    (a : Point A) (ha : a.N = 2*d*P+2*d*M) :
    MixedTangents a (2*d*M) q (signedPair D x y) := by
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

#print axioms CasselsOn.first
#print axioms CasselsOn.second
#print axioms CasselsOn.rectangle
end FourSelmer.Pick
