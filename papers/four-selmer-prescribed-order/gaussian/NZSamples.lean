import NZLaw
import PGTransfer
import XSApp

/-! Removing the spanning hypothesis for the families in Section 3. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Gaussian
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.PrimeSample
open FourSelmer.Pick

def Prescribed (R u v d X : ℝ) (h : ℕ) (P Q : Finset ℕ) (l k : ℤ) (ν : Bool) : Prop :=
  ∀ (τ : QFinPlaces) (σ : QRealPlace),
    Everywhere R u v d X h P (twists (2*h) Q) (realRow (rational τ σ) ν l k) (width l k)

variable {B : Finset ℕ} {a b c : ℕ} {κ R u v d : ℝ}

theorem uniform_order (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (a : ℕ)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (h3 : 0 ≤ d) :
    ∀ᶠ X : ℝ in atTop,
      ∀ (P : Finset ℕ) (l k : ℤ), Ready B P l k (control B a) X →
      ∀ (ν : Bool), (∀ p ∈ P, Application ν l k p) →
      Prescribed R u v d X (height κ X) P (pool hb (height κ X)) l k ν := by
  have hA := (show (1:ℝ) ≤ 4 by norm_num).trans (control_large B a)
  filter_upwards [general_order hb hk hu hA hR h1 h2 h3,application_L hb hk hu hA]
    with X e L P l k r ν app τ σ
  exact e P l k r.affine r.supported r.low_p r.low_n τ σ ν
    (L P l k r.affine r.supported r.low_p r.low_n ν app τ σ)

theorem fixed_order (f : FixedChoice a b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (h3 : 0 ≤ d) :
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Prescribed R u v d X h (fixed a b c X) (pool (odd_support f.shift.odd) h) a b false := by
  filter_upwards [uniform_order (odd_support f.shift.odd) a hk hu hR h1 h2 h3,
    fixed_ready f.shift hc] with X e r
  exact e _ _ _ r false fun _ => f.application hc

theorem center_order (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (h3 : 0 ≤ d) :
    ∀ᶠ k : ℕ in atTop, Center B k →
      let h := height κ k
      Prescribed R u v d k h (center B c k) (pool hb h) (-1) k true := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (uniform_order hb 1 hk hu hR h1 h2 h3),center_ready hb hc,eventually_gt_atTop (0:ℕ)]
    with k e r hk K
  exact e _ _ _ (r K) true fun _ => K.application hk hc

theorem powers_order (hb : Odd b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (h3 : 0 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let k := b*2^m
      let h := height κ k
      Prescribed R u v d k h (center b.primeFactors c k)
        (pool (odd_support hb) h) (-1) k true := by
  filter_upwards [(powers_increase hb).eventually
    (center_order (odd_support hb) hc hk hu hR h1 h2 h3),
    eventually_ge_atTop (3:ℕ)] with m e hm
  exact e (power_center hb hm)

#print axioms uniform_order
#print axioms fixed_order
#print axioms center_order
#print axioms powers_order
end FourSelmer.PrimeSample
