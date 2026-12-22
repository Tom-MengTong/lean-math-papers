import CurveAssembly

/-! Actual rows of the signed elliptic-curve family. At this point the
arithmetic inputs are local pairing evaluations on specified divisors,
the marked Selmer decomposition with quotient pairing, and the quadric
estimate. Control of the displayed average cost is a separate step. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

theorem from_curves {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (surf : Quad.Estimate A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (f : Marks (rational τ σ) ν l k (n+1) h P Q)
        (a : ReadingTable) (c : CrossTable), LocalProducts f a c →
      labeledGap P (twists (n+1) Q) 0 l k (width l k) (realRow (rational τ σ) ν l k)
        ((C/(log X)^r + charge P Q (good P l k h) (matrix f)) *
          ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨C,hC,H⟩ := from_diagram hb hk hu hA surf r
  refine ⟨C,hC,?_⟩
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,eventually_gt_atTop (A*M),
    eventually_gt_atTop A] with X h z hx hx'
  intro height Q n hn P l k ha u low low' τ σ ν f a c L
  have s := scope z ha u low (Q:=Q) rfl
  have big (p : ℕ) (hp : p ∈ P) : 1 < affineValue l k p := by
    by_contra! e
    have hu' : (affineValue l k p:ℝ) ≤ 1 := by exact_mod_cast e
    exact hx'.not_ge ((low' _ hp).trans (mul_le_of_le_one_right (by linarith) hu'))
  refine h n hn P l k ha u low big _ _ _ _ L.diagram (record_all f ?_)
  exact fun _ hm _ hp => row_size hb z s u hx hp (low _ hp) (low' _ hp) hm hn

#print axioms from_curves
end FourSelmer.Pick
