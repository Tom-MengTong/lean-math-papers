import ULInternal
import ULField
import ULScale

/-! The internal product at an arbitrary proper local solution equals
the split-symbol prescription, including intersecting supports. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace
noncomputable section
namespace FourSelmer.Place.Constancy
open Recip
variable {p h n : ℕ} {I J Q : Finset ℕ} {m : List ℕ} {u v : ℚ}
    {a c : Point (modulus I)}

lemma kills [Fact p.Prime] {B : ℕ} (s : SplitAt B p) : IsSquare (B:ℚ_[p]) :=
  ⟨root choices s,by rw [←sq,root_field choices s]⟩

theorem symbol [f : Fact p.Prime] (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hi : I ⊆ m.toFinset) (hj : J ⊆ m.toFinset)
    (ha : Has (modulus J) a.N) (hc : Has (modulus J) c.N)
    (b : Balanced J a.N c.N) (s : Site a c p) (j : Choices) :
    s.symbol (modulus J) =
      a.symbol j (modulus J) p * c.symbol j (modulus J) p := by
  have ha' : (modulus I:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (allowed H hm hi).nz
  have hb : (modulus J:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (allowed H hm hj).nz
  by_cases hs : SplitAt (modulus I) p
  · by_cases ht : IsSquare (modulus J:ℚ_[p])
    · have hr := root_field j hs
      rw [Site.symbol,Point.symbol,Point.symbol,dite_eq_left hs,dite_eq_left hs,
        H_square_right s.left_nz hb ht,H_square_right s.right_nz hb ht,
        H_square_right (a.val_ne hr) hb ht,H_square_right (c.val_ne hr) hb ht]
    exact internal_split s hs hb (has_H ha hb) (has_H hc hb) (b p hs.2.1 ht) j
  rw [Point.symbol,Point.symbol,dite_eq_right hs,dite_eq_right hs,one_mul]
  by_cases ht : p = 2
  · exact s.at_two ht (pool_target H hm hi hj).eight
  by_cases hy : SplitAt (modulus J) p
  · rw [Site.symbol,H_square_right s.left_nz hb (kills hy),
      H_square_right s.right_nz hb (kills hy),one_mul]
  exact internal_other s ha' hb (nonsplit ht H hm hi hj hs hy)

theorem all_internal (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (i : Both m I u v) (t : Both m J u v) (b : Balanced J u v)
    (ha : a.N = u) (hc : c.N = v)
    (av : ∀ q : ℕ, ∀ [Fact q.Prime], Nonempty (Site a c q)) :
    Tangents a c (modulus J) (sgn (value (u*v) I J)) := by
  refine ⟨av,?_⟩
  intro f _ hn loc
  have hq := (allowed H hm t.sub).nz
  rw [Both.evaluate H hm i t ha hc choices,Point.product,Point.product,
    ←finprod_mul_distrib (a.finite choices hq) (c.finite choices hq)]
  apply finprod_congr
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨s,e⟩ := loc p
    rw [←e]
    exact (symbol H hm i.sub t.sub (ha.symm ▸ t.first) (hc.symm ▸ t.second)
      (by rwa [ha,hc]) s choices).symm
  have hs : ¬SplitAt (modulus I) p := fun he => hp he.1
  simp [hn p hp,Point.symbol,hs]

#print axioms symbol
#print axioms all_internal
end FourSelmer.Place.Constancy
