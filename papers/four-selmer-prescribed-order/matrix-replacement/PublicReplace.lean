import SplitReplace
import PublicEntry

/-! The full ordered comparison of §7. We allow the test to use the
unchanged mixed block, in addition to the displayed data. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical

theorem full_split {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
        (s : Place.Fixed) (c : CrossTable),
      SplitProducts (Pool8.of_classes (dvd_mul_right 8 _) B h) f s c →
      Observe.comparison P Q l k (good P l k h) (matrix f) (width l k) (C/(log X)^r) := by
  obtain ⟨C,hC,H⟩ := Observe.by_entries (both:=True) hb hk hu hA (fun _ => surf) r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,eventually_gt_atTop A] with X h z hx
  intro m Q n hn P l k ha u low low' τ σ ν f s c L
  have d := scope z ha u low (Q:=Q) rfl
  have pos : ∀ p ∈ P, 0 < width l k p := by
    intro p hp
    refine card_pos.mpr (Nat.nonempty_primeFactors.mpr ?_)
    by_contra! e
    have hu' : (affineValue l k p:ℝ) ≤ 1 := by exact_mod_cast e
    exact hx.not_ge ((low' _ hp).trans (mul_le_of_le_one_right (by linarith) hu'))
  exact h n hn P l k ha u low _ _ _ (fun _ _ => filter_subset _ _)
    ((L.products d).diagram.entries d pos z.hh)

#print axioms full_split
end FourSelmer.Pick
