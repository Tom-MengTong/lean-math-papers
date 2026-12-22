import MXNeed
import MSRaw

import LCExists

/-! No local hypothesis (L), radical identification, or spanning
assumption on the Selmer representatives. The geometric comparison
is only required on the rows observed by the replacement. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

/-- Existence, pointwise uniqueness, and uniform arithmetic replacement
of the restrictions of Selmer pairings satisfying the tangent formula.
Uniqueness concerns only the tested rows, not the arbitrary padding. -/
theorem from_tangent {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool),
      ((TangentsAt τ σ ν l k P Q (n+1) h →
        ∃ D : Data (n+1), Restricted τ σ ν l k P Q h D ∧
          ∀ (τ' : QFinPlaces) (σ' : QRealPlace) (D' : Data (n+1)),
            Restricted τ' σ' ν l k P Q h D' →
            ∀ m p, Input P Q (n+1) h l k m p → D m p = D' m p) ∧
      ∀ D : Data (n+1), Restricted τ σ ν l k P Q h D →
        Observe.comparison P Q l k (good P l k h) D (width l k) (C/(log X)^r)) := by
  obtain ⟨C,hC,H⟩ := raw_honest hb hk hu hA r
  refine ⟨C,hC,?_⟩
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,eventually_gt_atTop (A*M),
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b))] with X e z hx hM
  intro h Q n hn P l k a u low low' τ σ ν
  have d := scope z a u low (Q:=Q) rfl
  have s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m) :=
    fun _ hm _ hp => row_size hb z d u hx hp (low _ hp) (low' _ hp) hm hn
  constructor
  · intro G
    obtain ⟨D,R⟩ := partial_exists d s (all_occurrences hb u hM rfl d s τ σ ν) G
    have old := Place.supported_old hb u hM (Q:=Q) rfl
    exact ⟨D,R,fun _ _ _ T _ _ i => R.unique T d old (s _ i.1 _ i.2.1) i⟩
  · intro D R
    exact e n hn P l k a u low low' ν D fun _ _ i => R.rules i (s _ i.1 _ i.2.1)

#print axioms from_tangent
end FourSelmer.Pick
