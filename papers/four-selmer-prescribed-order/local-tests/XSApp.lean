import XSCheck

/-! The hypothesis (L) for both applications, at the full window
and on every required coprime, spanning row of the sample. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

theorem application_L {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (ν : Bool), (∀ p ∈ P, Application ν l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace), HypothesisL τ σ ν l k P Q (2*h) := by
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [range_eventually hk hu hA,eventually_gt_atTop (A*M),
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b)),
    (height_tends hk).eventually (eventually_ge_atTop (1:ℕ))] with X z hx hM hh
  intro h Q P l k a u low low' ν app τ σ m hm p hp hc sp he
  let n := 2*h-1
  have hn : n+1 = 2*h := by unfold n h;omega
  rw [←hn] at hm
  have d := scope z a u low (Q:=Q) rfl
  have s := row_size hb z d u hx hp (low _ hp) (low' _ hp) hm hn
  have g := split_window hb u hM rfl d.pool hm (app p hp) s hc
  have L : LinkedRow l k p m :=
    fun _ ok => linked_row hb u hM rfl d (app p hp).slope hm hp ok
  exact localL_of_old d hm s L g sp ((app p hp).old_test s g)

#print axioms application_L
end FourSelmer.Pick
