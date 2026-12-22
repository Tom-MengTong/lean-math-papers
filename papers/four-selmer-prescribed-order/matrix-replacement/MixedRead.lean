import MixedProduct
import MixedAffine
import MixedNorm

/-! Public mixed table recovered explicitly. No p-dependent choices
of rational tangents appear in the table. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p a : ℕ} {l k : ℤ} {ν : Bool} {P Q J : Finset ℕ} {m : List ℕ} {v : Bit}

def mixTable (ν : Bool) (l k : ℤ) : CrossTable := fun m a J r =>
  if h : a.Prime then
    letI : Fact a.Prime := ⟨h⟩
    Place.mixedCode (splitBase ν k m a) choices J (relP l k r a)
  else 0

def pairMixed (ν : Bool) (l k : ℤ) (p : ℕ) (m : List ℕ) (a : ℕ) (J : Finset ℕ)
    (v : Bit) : Prop :=
  ∀ e : Place.Point a, e.N = 2 * twist m * (leftShift ν l p + rightShift ν l k p) →
    Place.MixedTangents e (2 * twist m * rightShift ν l k p) (modulus J) (sgn v)

theorem mixed_read (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset) (hp : p ∈ P)
    (hs : jacobiSym (p:ℤ) a = 1) (hj : J ⊆ m.toFinset)
    (hy : Eligible J (affineValue l k p)) (t : pairMixed ν l k p m a J v) :
    v = mixTable ν l k m a J (p%a) := by
  have ha' := (z.pool.in_tuple hm _ ha).1
  let _ : Fact a.Prime := ⟨ha'⟩
  have pos := z.positive _ hp
  obtain ⟨s,w⟩ := both_safe z old hm ha hp hs ν
  obtain ⟨he,he'⟩ := scaled_local z.pool hm ha s
  obtain ⟨hg,hg'⟩ := scaled_local z.pool hm ha w
  have hk := k_nonzero old (Place.from_tuple hm ha)
  have eq := S_shift ν pos
  have r := t (splitBase ν k m a) (by rw [eq]; exact he)
  rw [mixTable,dite_eq_left ha']
  change v = Place.mixedCode (splitBase ν k m a) choices J (relP l k (p%a) a)
  rw [rel_mod,relP]
  refine r.mixed z.pool hm ha hj hy ?_ ?_ he' hg' ?_ ?_ hk (rel_ne hk pos hy) choices
  · cases ν <;> simp [rightShift]
  · intro q inst
    rw [splitBase,he]; exact scaled_integer _ _ _ _
  · rw [splitBase,he,hg,←eq]; ring
  · rw [splitBase,he,hg,coordP,baseS,L_shift,baseP]; push_cast; ring

#print axioms mixed_read
end FourSelmer.Pick
