import CVCover
import CVMixed
/-! A projective solution with the prescribed square classes supplies
each of the three nonvanishing representatives used by the character sums. -/
noncomputable section
namespace FourSelmer.Place.Cover
variable {U V : ℚ} {A p : ℕ} [Fact p.Prime] {a c : Point A}

lemma ready_W (s : Sol (U:ℚ_[p]) V A 1 A) (hA : A ≠ 0) (hV : V ≠ 0)
    (ha : a.N = U+V) (hc : c.N = U) : Nonempty (Site a c p) := by
  have hn : a.N ≠ c.N := by rw [ha,hc]; exact fun h => hV (by linarith)
  refine available a c (u:=s.y) (v:=s.z) (w:=s.x) (t:=s.t) hA hn ?_ ?_
    (fun h i j => s.proper j h i)
  · simpa only [one_mul,ha,Rat.cast_add] using s.outer
  · simpa only [one_mul,hc] using s.left

lemma ready_Y (s : Sol (U:ℚ_[p]) V A A 1) (hA : A ≠ 0) (hU : U ≠ 0)
    (ha : a.N = -(U+V)) (hc : c.N = -V) : Nonempty (Site a c p) := by
  have hn : a.N ≠ c.N := by rw [ha,hc]; exact fun h => hU (by linarith)
  refine available a c (u:=s.z) (v:=s.y) (w:=s.x) (t:=s.t) hA hn ?_ ?_
    (fun h i j => s.proper j i h)
  · rw [ha,Rat.cast_neg,Rat.cast_add,neg_mul,←s.outer,one_mul,neg_sub]
  · rw [hc,Rat.cast_neg,neg_mul,←s.right,one_mul,neg_sub]

lemma ready_mixed (s : Sol (U:ℚ_[p]) V A 1 A) (hA : A ≠ 0) (hV : V ≠ 0)
    (ha : a.N = U+V) : Nonempty (MSite a V p) := by
  refine mixed_available a hA hV ?_ ?_ s.proper
  · simpa only [one_mul,ha,Rat.cast_add] using s.outer
  · rw [mul_sub,s.right]

#print axioms ready_W
#print axioms ready_Y
#print axioms ready_mixed
end FourSelmer.Place.Cover
