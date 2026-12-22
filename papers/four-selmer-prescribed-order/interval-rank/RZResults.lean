import RZSample
import ZZGeneral
import ULLayout

/-! Sections 7 and 8 on the same cohomological pairings. The first
estimate averages an absolute discrepancy over tuples. The second
gives an exceptional set of integers separately for every tuple. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical

theorem mixed_rank_and_replacement {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
        ∀ m ∈ tuples (n+1) Q, Diag.Window.Tail P X A l k h m D := by
  obtain ⟨C,hC,H⟩ := marked_replacement hb hk hu hA r
  refine ⟨C,hC,?_⟩
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,eventually_gt_atTop A,
    (height_tends hk).eventually (eventually_ge_atTop 65536),
    (height_tends hk).eventually (Signs.large_factor 34),
    eventually_gt_atTop (A*M),
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b))] with X e z ha hh hbig hx hM
  intro h Q n hn P l k a u low low' ν
  have d := scope z a u low (Q:=Q) rfl
  have s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m) :=
    fun _ hm _ hp => row_size hb z d u hx hp (low _ hp) (low' _ hp) hm hn
  have old := Place.supported_old hb u hM (Q:=Q) rfl
  have L : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m := by
    intro m hm p hp S ok
    have hl : l ≠ 0 := fun e => (s _ hm _ hp).lp (by rw [e]; exact dvd_zero _)
    exact linked_row hb u hM rfl d hl hm hp ok

  have big : ∀ q ∈ Q, 34 ≤ q := by
    intro q hq
    have hq' := ((mem_primePool _ _ _ _).mp hq).2.1
    exact Nat.cast_le.mp (hbig.trans hq'.le)
  obtain ⟨w,g⟩ := e n hn P l k a u low low' ν
  refine ⟨w,?_⟩
  intro τ σ ρ D R
  have T := (on_marks_iff ρ d old s L).mp R
  have v := (T.inverse d old s L).2.2
  obtain ⟨U,J,_⟩ := g τ σ ρ D R
  exact ⟨U,J,fun _ hm => Diag.Window.affine ha hh z a d old big low' hm hn D v⟩

#print axioms mixed_rank_and_replacement
end FourSelmer.Pick
