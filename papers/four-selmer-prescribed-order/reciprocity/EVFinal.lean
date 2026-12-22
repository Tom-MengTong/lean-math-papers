import EVRows
import RCMatrix

/-! Direct geometric realization of the norm-product replacement.
No hypothesis about a pre-existing pairing, the span of the labels
or the four-Selmer image. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical

def TangentData {n : ℕ} (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool)
    (l k : ℤ) (P Q : Finset ℕ) (h : ℕ) (D : Data (n+1)) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p →
    ∃ _he : (model ν l k p (twist m)).IsElliptic, TangentRow τ σ ν l k p m (D m p)

theorem path_to_geometry {n h : ℕ} {τ : QFinPlaces} {σ : QRealPlace} {ν : Bool}
    {l k : ℤ} {P Q : Finset ℕ} {D : Data (n+1)}
    (z : Scope P Q l k h) (old : Place.Old Q l k)
    (s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (occ : Occurrences τ σ ν l k P Q (n+1) h) (f : Computation ν l k P Q h D) :
    TangentData τ σ ν l k P Q h D := by
  intro m p i
  have size := s m i.1 p i.2.1
  have he := size.nonsingular ν
  obtain ⟨B,E,e⟩ := f _ _ i
  obtain ⟨a⟩ := has_chart z i.1 size E.aligned (occ _ _ i)
  refine ⟨he,?_⟩
  rw [e]
  exact Computed.realize z old i.2.1 i.1 size E a

theorem geometric_comparison {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      ∃ D : Data (n+1),
        (∀ (τ : QFinPlaces) (σ : QRealPlace), TangentData τ σ ν l k P Q h D) ∧
        Observe.comparison P Q l k (good P l k h) D (width l k) (C/(log X)^r) ∧
        ∀ (τ : QFinPlaces) (σ : QRealPlace) (D' : Data (n+1)),
          Restricted τ σ ν l k P Q h D' →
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
  obtain ⟨⟨D,f⟩,g⟩ := e n hn P l k a u low low' ν
  exact ⟨D,fun τ σ => path_to_geometry d old s (all_occurrences hb u hM rfl d s τ σ ν) f,g D f⟩

#print axioms path_to_geometry
#print axioms geometric_comparison
end FourSelmer.Pick
