import ZZMarked

/-! Section 7 for general affine samples, before imposing (L).
It suffices to give the genuine pairing in the marked basis on
the indicated subspace. Under (L) this is a presentation of
the first pairing on the full pure two-Selmer quotient. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical

theorem marked_replacement {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      ∀ ν : Bool,
      (∃ D : Data (n+1), ∀ (τ : QFinPlaces) (σ : QRealPlace) (ρ : CasselsRelations.Arith.Places),
        OnMarks τ σ ν l k P Q h D ρ ∧
        (HypothesisL τ σ ν l k P Q (2*h) → CurveData τ σ ν l k P Q h D ρ)) ∧
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ρ : CasselsRelations.Arith.Places) (D : Data (n+1)),
        OnMarks τ σ ν l k P Q h D ρ →
        Universal ν l k P Q h D ∧
        Observe.comparison P Q l k (good P l k h) D (width l k) (C/(log X)^r) ∧
        ∀ (τ' : QFinPlaces) (σ' : QRealPlace) (ρ' : CasselsRelations.Arith.Places) (D' : Data (n+1)),
          OnMarks τ' σ' ν l k P Q h D' ρ' ∨ Restricted τ' σ' ν l k P Q h D' →
          ∀ m p, Input P Q (n+1) h l k m p → D m p = D' m p := by
  obtain ⟨C,hC,H⟩ := actual_replacement hb hk hu hA r
  refine ⟨C,hC,?_⟩
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,full_rows hb hk hu hA,range_eventually hk hu hA,
    eventually_gt_atTop (A*M),
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b))] with X e y z hx hM
  intro h Q n hn P l k a u low low' ν
  have d := scope z a u low (Q:=Q) rfl
  have s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m) :=
    fun _ hm _ hp => row_size hb z d u hx hp (low _ hp) (low' _ hp) hm hn
  have old := Place.supported_old hb u hM (Q:=Q) rfl
  have L : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m := by
    intro m hm p hp S ok
    have hl : l ≠ 0 := fun e => (s _ hm _ hp).lp (by rw [e]; exact dvd_zero _)
    exact linked_row hb u hM rfl d hl hm hp ok
  have lift (τ : QFinPlaces) (σ : QRealPlace) (ρ : CasselsRelations.Arith.Places) (D : Data (n+1)) :
      OnMarks τ σ ν l k P Q h D ρ ↔ TangentData τ σ ν l k P Q h D :=
    on_marks_iff ρ d old s L
  obtain ⟨⟨D,f⟩,g⟩ := e n hn P l k a u low low' ν
  refine ⟨⟨D,?_⟩,?_⟩
  · intro τ σ ρ
    refine ⟨(lift _ _ ρ _).mpr (f τ σ),fun hyp => ?_⟩
    have G := (y P l k a u low low' τ σ ν hyp).1
    rw [←hn] at G
    exact (curve_iff ρ d old s L G).mpr (f τ σ)
  intro τ σ ρ E R
  obtain ⟨U,J,T⟩ := g τ σ E ((lift _ _ ρ _).mp R)
  refine ⟨U,J,?_⟩
  intro τ' σ' ρ' F hF
  exact T τ' σ' F (hF.imp (lift _ _ ρ' _).mp id)

#print axioms marked_replacement
end FourSelmer.Pick
