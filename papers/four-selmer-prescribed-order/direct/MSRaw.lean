import MSData
import QBridge
import RMSample

/-! The public observable for a supplied matrix. Every error term
is uniform in that matrix subject to the three tangent rules. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
open scoped Classical

theorem raw_honest {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      ∀ (ν : Bool) (D : Data (n+1)), HonestRows P Q h ν l k D →
      Observe.comparison P Q l k (good P l k h) D (width l k) (C/(log X)^r) := by
  obtain ⟨K,_,hK⟩ := Arc.Expand.estimate
  have e : A ≤ max A K := le_max_left _ _
  obtain ⟨C,hC,H⟩ := Observe.by_entries (both:=True) hb hk hu (hA.trans e)
    (fun _ => hK _ (le_max_right _ _)) r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,eventually_gt_atTop A,
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b))] with X h z hx hM
  intro m Q n hn P l k ha u low low' ν D L
  obtain ⟨ha',hu'⟩ := extend_sample e (hA.trans hx.le) ha u
  have d := scope z ha u low (Q:=Q) rfl
  have old := Place.supported_old hb u hM (Q:=Q) rfl
  exact h n hn P l k ha' hu'
    (fun p hp => (low p hp).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)))
    _ _ _ (fun _ _ => filter_subset _ _)
    ((L.diagram d old).entries d (Diag.width_pos hA hx low') z.hh)

#print axioms raw_honest
end
end FourSelmer.Pick
