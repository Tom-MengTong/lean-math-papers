import ZYRead
import ZWLabels

/-! All three tests on the curve's first cohomological pairing.
There is no condition on the intersection of the two supports. -/
noncomputable section
open CasselsRelations.Arith FourSelmer.NormGrid
open scoped Classical
namespace FourSelmer.Bridge
open FourSelmer.Pick FourSelmer.Place FourSelmer.Place.Cover FourSelmer.Place.Recip
variable {d P M : ℚ} {τ : QFinPlaces} {σ : QRealPlace} [(Family.curve d P M).IsElliptic]
    {ρ : CasselsRelations.Arith.Places} {x y : Two (Family.curve d P M) τ σ}
    {h n : ℕ} {Q I J : Finset ℕ} {m : List ℕ}
    (u : Absolute.Complete (Family.curve d P M) ρ)
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (L : Pool8 h Q) (ht : m ∈ tuples n Q)
local notation "U" => 2*d*P
local notation "V" => 2*d*M
local notation "b" => modulus I
local notation "q" => modulus J

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 210000
include hd hp hm hs L ht

theorem first_test (X : Represents x U V b 1 b) (Y : Represents y U V q 1 q)
    (s : Both m I (U+V) U) (t : Both m J (U+V) U) :
    TestedW b q U V (Split.first u x y) := by
  refine ⟨s.first,s.second,?_⟩
  intro a c ha hc
  have av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p) := by
    intro p _
    obtain ⟨w⟩ := X.local_all p hd hp hm hs
    simp only [Rat.cast_natCast,Rat.cast_one] at w
    exact ready_W w X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hm) ha hc
  obtain ⟨f,hf,hn,atp,e⟩ := w_read u (frame_of_data hd hp hm hs) X.index Y.index
    (fun _ _ => labels_orthogonal L ht s.sub t.sub) X Y ha hc av
  refine ⟨f,hf,hn,?_,e⟩
  intro p _
  obtain ⟨w,r⟩ := atp p
  rw [←r]
  exact hit_W ha hc w

theorem second_test (X : Represents x U V b b 1) (Y : Represents y U V q q 1)
    (s : Both m I (-(U+V)) (-V)) (t : Both m J (-(U+V)) (-V)) :
    TestedY b q U V (Split.first u x y) := by
  refine ⟨s.first,s.second,?_⟩
  intro a c ha hc
  have av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p) := by
    intro p _
    obtain ⟨w⟩ := X.local_all p hd hp hm hs
    simp only [Rat.cast_natCast,Rat.cast_one] at w
    exact ready_Y w X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hp) ha hc
  obtain ⟨f,hf,hn,atp,e⟩ := y_read u (frame_of_data hd hp hm hs) X.index Y.index
    (fun _ _ => labels_orthogonal L ht s.sub t.sub) X Y ha hc av
  refine ⟨f,hf,hn,?_,e⟩
  intro p _
  obtain ⟨w,r⟩ := atp p
  rw [←r]
  exact hit_Y ha hc w

theorem cross_test (X : Represents x U V b 1 b) (Y : Represents y U V q q 1)
    (s : Both m I (U+V) U) (t : Both m J (-(U+V)) (-V)) :
    TestedWY b q U V (Split.first u x y) := by
  obtain ⟨a,ha⟩ := s.first
  obtain ⟨c,hc⟩ := s.second
  exact tested_cross hd hp hm hs X a ha (wy_read u (frame_of_data hd hp hm hs)
    X.index Y.index (fun _ _ => labels_orthogonal L ht s.sub t.sub) X Y ha hc)

#print axioms first_test
#print axioms second_test
#print axioms cross_test
end FourSelmer.Bridge
