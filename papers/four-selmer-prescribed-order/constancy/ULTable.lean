import ULCompare
import EVTable
import RCAxes

/-! Verify the complete mixed rule, allowing every choice of first
tangent and every nonvanishing local evaluation. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Place FourSelmer.Place.Recip FourSelmer.Place.Constancy
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p a : ℕ} {l k : ℤ} {ν : Bool} {P Q J : Finset ℕ} {m : List ℕ}

theorem mixed_data [Fact a.Prime] (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset) (hp : p ∈ P)
    (hs : jacobiSym (p:ℤ) a = 1) (hy : Eligible J (affineValue l k p))
    (y : Both m J (-(Urow ν l p m+Vrow ν l k p m)) (-(Vrow ν l k p m)))
    (b : Balanced J (Urow ν l p m+Vrow ν l k p m) (Vrow ν l k p m)) :
    MixedData a J (Urow ν l p m+Vrow ν l k p m) (Vrow ν l k p m) := by
  obtain ⟨s,w⟩ := both_safe z old hm ha hp hs ν
  obtain ⟨he,he'⟩ := scaled_local z.pool hm ha s
  obtain ⟨hg,hg'⟩ := scaled_local z.pool hm ha w
  rw [he] at he'
  rw [hg] at hg'
  have hx : Has (modulus J) (-1) := by
    rcases J.eq_empty_or_nonempty with rfl|h
    · exact has_empty (by norm_num)
    exact has_neg z.pool (y.sub.trans (from_tuple hm)) h
  refine ⟨mixed_away z.pool hm ha y.sub hy ?_,b,
    by simpa only [neg_one_mul,neg_neg] using hx.mul y.first,
    by simpa only [neg_one_mul,neg_neg] using hx.mul y.second,?_,?_,?_⟩
  · cases ν <;> simp [Vrow,rightShift]
  · intro q _
    rw [Urow,Vrow,←mul_add,S_shift ν (z.positive _ hp)]
    exact scaled_integer _ _ _ _
  · rw [Urow,Vrow,←mul_add,S_shift ν (z.positive _ hp)]; exact he'
  · rw [Rat.cast_add,add_sub_cancel_right]; exact hg'

theorem entire_table (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset) (hp : p ∈ P)
    (hs : jacobiSym (p:ℤ) a = 1) (hy : Eligible J (affineValue l k p))
    (y : Both m J (-(Urow ν l p m+Vrow ν l k p m)) (-(Vrow ν l k p m)))
    (b : Balanced J (Urow ν l p m+Vrow ν l k p m) (Vrow ν l k p m))
    (av : ∀ e : Point a, e.N = Urow ν l p m+Vrow ν l k p m →
      ∀ q : ℕ, ∀ [Fact q.Prime], Nonempty (MSite e (Vrow ν l k p m) q)) :
    pairMixed ν l k p m a J (mixTable ν l k m a J (p%a)) := by
  let _ : Fact a.Prime := ⟨(z.pool.in_tuple hm _ ha).1⟩
  have g := mixed_data z old hm ha hp hs hy y b
  have he : (splitBase ν k m a).N = Urow ν l p m+Vrow ν l k p m := by
    rw [Urow,Vrow,←mul_add,S_shift ν (z.positive _ hp)]
    exact (scaled_local z.pool hm ha (both_safe z old hm ha hp hs ν).1).1
  have f := mixed_eval z old hm ha hp hs y.sub hy ν (av _ he)
  intro e h
  rw [mul_add] at h
  exact all_mixed z.pool hm ha y.sub g h he (av _ h) f

#print axioms entire_table
end FourSelmer.Pick
