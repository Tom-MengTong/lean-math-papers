import ZZEntries
import XFReport

/-! No comparison assumption on any row. The retained rows all
admit a labelled divisor chart and the actual lift criterion. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
set_option maxHeartbeats 1600000

theorem true_fibres {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool),
      HypothesisL τ σ ν l k P Q (2*h) →
      FibreTests τ σ ν l k P Q (2*h) h := by
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [range_eventually hk hu hA,eventually_gt_atTop (A*M),
    (height_tends hk).eventually (eventually_ge_atTop M),
    (height_tends hk).eventually (eventually_ge_atTop (1:ℕ))] with X z hx hM hh
  intro h Q P l k a u low low' τ σ ν L
  let n := 2*h-1
  have hn : n+1 = 2*h := by unfold n h;omega
  rw [←hn] at L ⊢
  have d := scope z a u low (Q:=Q) rfl
  have old := Place.supported_old hb u hM (Q:=Q) rfl
  intro m p i he
  have t := row_size hb z d u hx i.2.1 (low _ i.2.1) (low' _ i.2.1) i.1 hn
  have hl : l ≠ 0 := fun e => t.lp (by rw [e]; exact dvd_zero _)
  have R : LinkedRow l k p m := fun _ ok => linked_row hb u hM rfl d hl i.1 i.2.1 ok
  have g := L m i.1 p i.2.1 i.2.2.1 i.2.2.2.1
  have C := LocalL.covered g d.pool i.1
  obtain ⟨D,r⟩ := LinkedRow.presentation d old i.2.1 i.1 t R ν
  have J : TangentRow τ σ ν l k p m D := r τ σ
  obtain ⟨f⟩ := J.atlas
  exact Split.lifting_on_chart d old i.2.1 i.1 t J.layout f R C

#print axioms true_fibres
end FourSelmer.Pick
