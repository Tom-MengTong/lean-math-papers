import PGTransfer
import ZZCompare

/-! Section 7. Matrix comparison on the full prime samples of Section 3. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.PrimeSample
open FourSelmer.Pick

variable {B : Finset ℕ} {a b c : ℕ} {κ s : ℝ}

def MatrixBound : Estimate := fun P Q l k ν h ε =>
  ∀ (n : ℕ) (_ : n+1 = 2*h),
  (∃ D : Data (n+1), ∀ (τ : QFinPlaces) (σ : QRealPlace) (ρ : CasselsRelations.Arith.Places), CurveData τ σ ν l k P Q h D ρ) ∧
  ∀ (τ : QFinPlaces) (σ : QRealPlace) (ρ : CasselsRelations.Arith.Places) (D : Data (n+1)),
    CurveData τ σ ν l k P Q h D ρ →
    Universal ν l k P Q h D ∧
    Observe.comparison P Q l k (good P l k h) D (width l k) ε ∧
    ∀ (τ' : QFinPlaces) (σ' : QRealPlace) (ρ' : CasselsRelations.Arith.Places) (D' : Data (n+1)),
      CurveData τ' σ' ν l k P Q h D' ρ' ∨ Restricted τ' σ' ν l k P Q h D' →
      ∀ m p, Input P Q (n+1) h l k m p → D m p = D' m p

theorem matrix_uniform (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (a : ℕ)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    Uniform MatrixBound hb (control B a) κ s := by
  have hA := (show (1:ℝ) ≤ 4 by norm_num).trans (control_large B a)
  obtain ⟨C,hC,H⟩ := curve_matrix_replacement hb hk hu hA s
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with X e P l k r ν app n hn
  exact e n hn P l k r.affine r.supported r.low_p r.low_n ν app

theorem fixed_matrix (f : FixedChoice a b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      MatrixBound (PrimeSample.fixed a b c X) (pool (odd_support f.shift.odd) h) a b false h
        (C/(log X)^s) :=
  (matrix_uniform (odd_support f.shift.odd) a hk hu s).fixed f hc

theorem center_matrix (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, Center B k →
      let h := height κ k
      MatrixBound (PrimeSample.center B c k) (pool hb h) (-1) k true h (C/(log k)^s) :=
  (matrix_uniform hb 1 hk hu s).center hc

theorem powers_matrix (hb : Odd b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop,
      let k := b*2^v
      let h := height κ k
      MatrixBound (PrimeSample.center b.primeFactors c k) (pool (odd_support hb) h) (-1) k true h
        (C/(log k)^s) :=
  (matrix_uniform (odd_support hb) 1 hk hu s).powers hb hc

theorem gap_two_matrix (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      MatrixBound (fixed 1 2 c X) (window (classes 8 ∅) h) 1 2 false h (C/(log X)^s) := by
  have a : ∀ (B : Finset ℕ) (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q), B = ∅ →
      ∀ h, pool hb h = window (classes 8 ∅) h := by
    rintro _ _ rfl h
    rfl
  simpa only [a _ (odd_support gap.shift.odd) Nat.primeFactors_one,Nat.cast_one,Nat.cast_ofNat] using fixed_matrix gap hc hk hu s

#print axioms fixed_matrix
#print axioms center_matrix
#print axioms powers_matrix
#print axioms gap_two_matrix
end FourSelmer.PrimeSample
