import ULLayout

/-! Existence, pointwise uniqueness, universal tangent rules and the
uniform arithmetic replacement estimate for actual geometric readings.
No pairing or matrix comparison law is assumed. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 820000 in
theorem has_embeddings : Nonempty QFinPlaces ∧ Nonempty QRealPlace :=
  ⟨⟨fun _ => IsSepClosed.lift⟩,⟨IsSepClosed.lift⟩⟩

theorem actual_replacement {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      (∃ D : Data (n+1), ∀ (τ : QFinPlaces) (σ : QRealPlace), TangentData τ σ ν l k P Q h D) ∧
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (D : Data (n+1)),
        TangentData τ σ ν l k P Q h D →
        Universal ν l k P Q h D ∧
        Observe.comparison P Q l k (good P l k h) D (width l k) (C/(log X)^r) ∧
        ∀ (τ' : QFinPlaces) (σ' : QRealPlace) (D' : Data (n+1)),
          TangentData τ' σ' ν l k P Q h D' ∨ Restricted τ' σ' ν l k P Q h D' →
          ∀ m p, Input P Q (n+1) h l k m p → D m p = D' m p := by
  obtain ⟨C,hC,H⟩ := computed_comparison hb hk hu hA r
  refine ⟨C,hC,?_⟩
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,eventually_gt_atTop (A*M),
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b))] with X e z hx hM
  intro h Q n hn P l k a u low low' ν
  have d := scope z a u low (Q:=Q) rfl
  have s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m) :=
    fun _ hm _ hp => row_size hb z d u hx hp (low _ hp) (low' _ hp) hm hn
  have old := Place.supported_old hb u hM (Q:=Q) rfl
  have L : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m := by
    intro m hm p hp S ok
    have hl : l ≠ 0 := fun e => (s _ hm _ hp).lp (by rw [e]; exact dvd_zero _)
    exact linked_row hb u hM rfl d hl hm hp ok
  obtain ⟨⟨D,f⟩,g⟩ := e n hn P l k a u low low' ν
  refine ⟨⟨D,fun τ σ => path_to_geometry d old s (all_occurrences hb u hM rfl d s τ σ ν) f⟩,?_⟩
  intro τ σ E R
  obtain ⟨T,U,_⟩ := TangentData.inverse d old s L R
  refine ⟨U,(g E T).1,?_⟩
  intro τ' σ' F hF m p i
  rcases hF with t|t
  · exact Computation.unique d old s T (TangentData.inverse d old s L t).1 i
  exact (g E T).2 τ' σ' F t _ _ i

#print axioms has_embeddings
#print axioms actual_replacement
end FourSelmer.Pick
