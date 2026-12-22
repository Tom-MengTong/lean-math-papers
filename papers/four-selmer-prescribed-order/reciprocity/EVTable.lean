import EVMixed
/-! The public rectangular table gives an attainable product, with
a common rational tangent independent of the moving prime. -/
open FourSelmer.Place
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p a : ℕ} {l k : ℤ} {ν : Bool} {P Q J : Finset ℕ} {m : List ℕ} {v : Bit}

theorem mixed_eval (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset) (hp : p ∈ P)
    (hs : jacobiSym (p:ℤ) a = 1) (hj : J ⊆ m.toFinset)
    (hy : Eligible J (affineValue l k p)) (ν : Bool)
    (av : ∀ q : ℕ, ∀ [Fact q.Prime],
      Nonempty (MSite (splitBase ν k m a) (2*twist m*rightShift ν l k p) q)) :
    MSite.Reads (splitBase ν k m a) (2*twist m*rightShift ν l k p) (modulus J)
      (sgn (mixTable ν l k m a J (p%a))) := by
  have ha' := (z.pool.in_tuple hm _ ha).1
  let _ : Fact a.Prime := ⟨ha'⟩
  have pos := z.positive _ hp
  obtain ⟨s,w⟩ := both_safe z old hm ha hp hs ν
  obtain ⟨he,he'⟩ := scaled_local z.pool hm ha s
  obtain ⟨hg,hg'⟩ := scaled_local z.pool hm ha w
  have hk := k_nonzero old (Place.from_tuple hm ha)
  have eq := S_shift ν pos
  rw [mixTable,dite_eq_left ha']
  change MSite.Reads _ _ _ (sgn (Place.mixedCode (splitBase ν k m a) choices J (relP l k (p%a) a)))
  rw [rel_mod,relP]
  refine MSite.read_mixed av z.pool hm ha hj hy ?_ ?_ he' hg' ?_ ?_ hk (rel_ne hk pos hy) choices
  · cases ν <;> simp [rightShift]
  · intro q inst
    rw [splitBase,he]; exact scaled_integer _ _ _ _
  · rw [splitBase,he,hg,←eq]; ring
  · rw [splitBase,he,hg,coordP,baseS,L_shift,baseP]; push_cast; ring

#print axioms mixed_eval
end FourSelmer.Pick
