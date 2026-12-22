import RZPeriod
import AffineCharacter
import NormAddress

/-! Two affine masks on an ambient interval. Bijectivity is used
separately for the two signs, without independence within one field. -/
open Finset Real FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag.Window
variable {q h n : ℕ} {l k : ℤ} {S Q : Finset ℕ} {m : List ℕ} {ν : Bool}

lemma along [Fact q.Prime] (E : Mask) (u : ZMod q ≃ ZMod q) (odd : q ≠ 2)
    (e : ∀ x, E q x ↔ chi q (u x) = 1) : Balanced E q := by
  intro
  have a : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact odd
  have g (x : ZMod q) : sign E q x = (Signs.sign (u x) : ℝ) := by
    rw [sign, Signs.sign, e, ch_eq]
    simp
  simp_rw [g]
  rw [←Int.cast_sum,u.sum_comp Signs.sign,Signs.sign_sum a]
  simp

def first (ν : Bool) (l k : ℤ) (m : List ℕ) : Mask :=
  fun q => (panel ν l k m q).row

def second (ν : Bool) (l k : ℤ) (m : List ℕ) : Mask :=
  fun q => (panel ν l k m q).col

theorem both (ν : Bool) (H : Pool8 h Q) (old : Place.Old Q l k)
    (hm : m ∈ tuples n Q) (big : ∀ q ∈ Q, 34 ≤ q) :
    DenseMask m.toFinset (first ν l k m) ∧ DenseMask m.toFinset (second ν l k m) := by
  have hq (q) (ha : q ∈ m.toFinset) := Place.from_tuple hm ha
  have pp (q) (ha : q ∈ m.toFinset) := (H.basic _ (hq q ha)).1
  have ne (q) (ha : q ∈ m.toFinset) : q ≠ 2 := ne_of_gt (lt_of_lt_of_le
    (show 2 < 34 by decide) (big q (hq q ha)))
  constructor
  · intro q ha
    let _ : Fact q.Prime := ⟨pp q ha⟩
    refine ⟨pp q ha,along _ (Equiv.refl _) (ne q ha) ?_⟩
    intro x
    simp only [first,panel,dite_eq_left (pp q ha),residue,Equiv.refl_apply]
  intro q ha
  let _ : Fact q.Prime := ⟨pp q ha⟩
  have hl := (safe_chi (ne q ha) (old.haveL _ (singleton_subset_iff.mpr (hq q ha))
    (singleton_nonempty q))).1
  let u := (Equiv.mulLeft₀ (l:ZMod q) hl).trans (Equiv.addRight (k:ZMod q))
  refine ⟨pp q ha,along _ u (ne q ha) ?_⟩
  intro x
  rw [second,panel,dite_eq_left (pp q ha)]
  rfl

#print axioms both
end FourSelmer.Diag.Window
