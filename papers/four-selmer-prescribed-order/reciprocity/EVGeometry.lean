import EVRead
import MXRead

/-! Witnesses on the three types of marked classes. The rational
lines on the two internal blocks are allowed to vary freely. -/
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open Finset FourSelmer.NormGrid FourSelmer.Replace FourSelmer.Place FourSelmer.Place.Cover
namespace FourSelmer.Pick

def TestedW (A q : ℕ) (U V : ℚ) (v : Bit) : Prop :=
  Has A (U+V) ∧ Has A U ∧
    ∀ a c : Point A, ∀ ha : a.N = U+V, ∀ hc : c.N = U,
    Other.z.Observed (U:=U) (V:=V) (a:=A) (b:=1) (c:=A)
      (Line.forward a ha) (Line.forward c hc) q (sgn v)

def TestedY (A q : ℕ) (U V : ℚ) (v : Bit) : Prop :=
  Has A (-(U+V)) ∧ Has A (-V) ∧
    ∀ a c : Point A, ∀ ha : a.N = -(U+V), ∀ hc : c.N = -V,
    Other.y.Observed (U:=U) (V:=V) (a:=A) (b:=A) (c:=1)
      (Line.reverse a ha) (Line.reverse c hc) q (sgn v)

def TestedWY (A q : ℕ) (U V : ℚ) (v : Bit) : Prop :=
  ∃ (a : Point A) (h : A ≠ 0) (ha : a.N = U+V),
    Other.y.Observed (U:=U) (V:=V) (a:=A) (b:=1) (c:=A)
      (Line.forward a ha) (Line.diagonal h V) q (sgn v)

variable {τ : QFinPlaces} {σ : QRealPlace} {d P M : ℚ} [(Family.curve d P M).IsElliptic]
    {x : Two (Family.curve d P M) τ σ} {A q : ℕ} {n h : ℕ}
    {I J Q : Finset ℕ} {m : List ℕ} {v : Bit}
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
open Recip

include hd hp hm hs
theorem tested_first
    (H : Pool8 h Q) (ht : m ∈ tuples n Q)
    (X : Represents x (2*d*P) (2*d*M) (modulus I) 1 (modulus I))
    (s : Both m I (2*d*P+2*d*M) (2*d*P)) (t : Both m J (2*d*P+2*d*M) (2*d*P)) :
    TestedW (modulus I) (modulus J) (2*d*P) (2*d*M)
      (value ((2*d*P+2*d*M)*(2*d*P)) I J) := by
  refine ⟨s.first,s.second,?_⟩
  intro a c ha hc
  have av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p) := by
    intro p _
    obtain ⟨w⟩ := X.local_all p hd hp hm hs
    simp only [Rat.cast_natCast,Rat.cast_one] at w
    exact ready_W w X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hm) ha hc
  obtain ⟨f,hf,hn,atp,e⟩ := Both.read H ht s t ha hc av
  refine ⟨f,hf,hn,?_,e⟩
  intro p _
  obtain ⟨w,r⟩ := atp p
  rw [←r]
  exact hit_W ha hc w

theorem tested_second
    (H : Pool8 h Q) (ht : m ∈ tuples n Q)
    (X : Represents x (2*d*P) (2*d*M) (modulus I) (modulus I) 1)
    (s : Both m I (-(2*d*P+2*d*M)) (-(2*d*M))) (t : Both m J (-(2*d*P+2*d*M)) (-(2*d*M))) :
    TestedY (modulus I) (modulus J) (2*d*P) (2*d*M)
      (value ((-(2*d*P+2*d*M))*(-(2*d*M))) I J) := by
  refine ⟨s.first,s.second,?_⟩
  intro a c ha hc
  have av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p) := by
    intro p _
    obtain ⟨w⟩ := X.local_all p hd hp hm hs
    simp only [Rat.cast_natCast,Rat.cast_one] at w
    exact ready_Y w X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hp) ha hc
  obtain ⟨f,hf,hn,atp,e⟩ := Both.read H ht s t ha hc av
  refine ⟨f,hf,hn,?_,e⟩
  intro p _
  obtain ⟨w,r⟩ := atp p
  rw [←r]
  exact hit_Y ha hc w

theorem tested_cross (X : Represents x (2*d*P) (2*d*M) A 1 A)
    (a : Point A) (ha : a.N = 2*d*P+2*d*M)
    (read : (∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (MSite a (2*d*M) p)) →
      MSite.Reads a (2*d*M) q (sgn v)) :
    TestedWY A q (2*d*P) (2*d*M) v := by
  have av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (MSite a (2*d*M) p) := by
    intro p _
    obtain ⟨w⟩ := X.local_all p hd hp hm hs
    simp only [Rat.cast_natCast,Rat.cast_one] at w
    exact ready_mixed w X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hm) ha
  obtain ⟨f,hf,hn,atp,e⟩ := read av
  refine ⟨a,X.index,ha,f,hf,hn,?_,e⟩
  intro p _
  obtain ⟨w,r⟩ := atp p
  rw [←r]
  exact hit_mixed X.index ha w

#print axioms tested_first
#print axioms tested_second
#print axioms tested_cross
end FourSelmer.Pick
