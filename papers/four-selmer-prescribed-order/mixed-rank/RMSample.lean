import RMSavings
/-! Put the mixed-rank estimate on the scale of the affine sample. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid FourSelmer.Chart
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag
variable {X κ A : ℝ} {l k : ℤ} {P Q B : Finset ℕ} {h n j : ℕ} {m : List ℕ}
    {V : Places} {ν : Bool}

lemma extent (hx : Range X A h j) (a : AffineSample B P l k A X)
    (z : Scope P Q l k h) (hm : m ∈ tuples (n+1) Q) (hn : n+1 = 2*h) :
    P ⊆ range (⌈A*X⌉₊+1) ∧ (twist m:ℝ) ≤ X := by
  constructor
  · intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp
      ((a.cutoffP p hp).trans (Nat.le_ceil (A*X)))))
  · have ht := (twist_bounds z.pool hm hn).2
    have hu := (cap_mono h (by norm_num : (160:ℝ) ≤ 321)).trans hx.high
    exact ht.trans (hu.trans (Real.sqrt_le_iff.mpr
      ⟨zero_le_one.trans hx.hx,by nlinarith [hx.hx]⟩))

lemma width_pos (hA : 1 ≤ A) (ha : A < X) (low' : ∀ p ∈ P, X ≤ A*affineValue l k p) :
    ∀ p ∈ P, 0 < width l k p := by
  intro p hp
  refine card_pos.mpr (Nat.nonempty_primeFactors.mpr ?_)
  by_contra! e
  have hu' : (affineValue l k p:ℝ) ≤ 1 := by exact_mod_cast e
  exact ha.not_ge ((low' _ hp).trans (mul_le_of_le_one_right (by linarith) hu'))

theorem saving (hk : 0 < κ) (hx : exp 1 ≤ X) (ha : A < X) (hh : 65536 ≤ height κ X)
    (z : Range X A (height κ X) j) (a : AffineSample B P l k A X)
    (d : Scope P Q l k (height κ X)) (old : Place.Old Q l k) (big : ∀ q ∈ Q, 34 ≤ q)
    (low' : ∀ p ∈ P, X ≤ A*affineValue l k p)
    (hm : m ∈ tuples (n+1) Q) (hn : n+1 = 2*height κ X)
    (f : Marks V ν l k (n+1) (height κ X) P Q)
    (rule : ∀ p e, MixedRule ν l k p m (f m p e).frame) (r : ℝ) :
    (∑ p ∈ good P l k (height κ X) m, (matrix f m p).expense) ≤
      rankBudget κ A r / (log X)^r * P.card := by
  obtain ⟨hP,hd⟩ := extent z a d hm hn
  have he := retained d old hm big hP (width_pos z.hf ha low') f rule (height κ X/256)
  refine he.trans ?_
  rw [hn]
  exact truncate hk z.hf hx hh a hd r

#print axioms saving
end FourSelmer.Diag
