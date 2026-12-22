import RCAgreement
import LCMatrix
/-! A norm product matrix always exists. Replacement is unconditional
for this matrix. Agreement with geometric restrictions is pointwise. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical

theorem computed_comparison {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      ∀ (ν : Bool),
      (∃ D : Data (n+1), Computation ν l k P Q h D) ∧
      ∀ (D : Data (n+1)), Computation ν l k P Q h D →
        Observe.comparison P Q l k (good P l k h) D (width l k) (C/(log X)^r) ∧
        ∀ (τ : QFinPlaces) (σ : QRealPlace) (D' : Data (n+1)),
          Restricted τ σ ν l k P Q h D' →
          ∀ m p, Input P Q (n+1) h l k m p → D m p = D' m p := by
  obtain ⟨K,_,hK⟩ := Arc.Expand.estimate
  have e : A ≤ max A K := le_max_left _ _
  obtain ⟨C,hC,H⟩ := Observe.by_entries (both:=True) hb hk hu (hA.trans e)
    (fun _ => hK _ (le_max_right _ _)) r
  refine ⟨C,hC,?_⟩
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,eventually_gt_atTop A,eventually_gt_atTop (A*M),
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b))] with X h z hx hm hM
  intro m Q n hn P l k ha u low low' ν
  obtain ⟨ha',hu'⟩ := extend_sample e (hA.trans hx.le) ha u
  have d := scope z ha u low (Q:=Q) rfl
  have old := Place.supported_old hb u hM (Q:=Q) rfl
  have s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m) :=
    fun _ ht _ hp => row_size hb z d u hm hp (low _ hp) (low' _ hp) ht hn
  refine ⟨compute_rows d old s ν, fun D L => ⟨?_,fun _ _ _ g _ _ i =>
    Computation.agrees d old s L g i⟩⟩
  exact h n hn P l k ha' hu'
    (fun p hp => (low p hp).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)))
    _ _ _ (fun _ _ => filter_subset _ _)
    ((Computation.diagram d old s L).entries d (Diag.width_pos hA hx low') z.hh)

#print axioms computed_comparison
end FourSelmer.Pick
