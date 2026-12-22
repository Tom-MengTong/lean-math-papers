import PGInstance

/-! Uniform transfer from the affine estimates to the two prime samples. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.PrimeSample
open FourSelmer.Pick

variable {B : Finset ℕ} {a b c : ℕ} {κ s : ℝ}

def pool (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (h : ℕ) : Finset ℕ :=
  letI : NeZero (modulus B) := ⟨(modulus_conditions hb).1.ne'⟩
  window (classes (modulus B) B) h

/-- Estimates depending on the prime set, the prime window for d, coefficients,
the sign choice, h and the allowed error. -/
abbrev Estimate := Finset ℕ → Finset ℕ → ℤ → ℤ → Bool → ℕ → ℝ → Prop

def Uniform (F : Estimate) (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q)
    (A κ s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (P : Finset ℕ) (l k : ℤ), Ready B P l k A X →
    ∀ (ν : Bool), (∀ p ∈ P, Application ν l k p) →
    F P (pool hb (height κ X)) l k ν (height κ X) (C/(log X)^s)

theorem Uniform.fixed {F : Estimate} (f : FixedChoice a b) (hc : c=3 ∨ c=5)
    (H : Uniform F (odd_support f.shift.odd) (control a.primeFactors a) κ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      F (PrimeSample.fixed a b c X) (pool (odd_support f.shift.odd) h) a b false h
        (C/(log X)^s) := by
  obtain ⟨C,hC,H⟩ := H
  refine ⟨C,hC,?_⟩
  filter_upwards [H,fixed_ready f.shift hc] with X e r
  exact e _ _ _ r false fun _ => f.application hc

theorem Uniform.center {F : Estimate} {hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q}
    (hc : c=3 ∨ c=5) (H : Uniform F hb (control B 1) κ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, Center B k →
      let h := height κ k
      F (PrimeSample.center B c k) (pool hb h) (-1) k true h (C/(log k)^s) := by
  obtain ⟨C,hC,H⟩ := H
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H,center_ready hb hc,
    eventually_gt_atTop (0:ℕ)] with k e r hk K
  exact e _ _ _ (r K) true fun _ => K.application hk hc

theorem Uniform.powers {F : Estimate} (hb : Odd b) (hc : c=3 ∨ c=5)
    (H : Uniform F (odd_support hb) (control b.primeFactors 1) κ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop,
      let k := b*2^v
      let h := height κ k
      F (PrimeSample.center b.primeFactors c k) (pool (odd_support hb) h) (-1) k true h
        (C/(log k)^s) := by
  obtain ⟨C,hC,H'⟩ := H.center hc
  refine ⟨C,hC,?_⟩
  filter_upwards [(powers_increase hb).eventually H',eventually_ge_atTop (3:ℕ)] with v e hv
  exact e (power_center hb hv)

#print axioms Uniform.fixed
#print axioms Uniform.center
#print axioms Uniform.powers
end FourSelmer.PrimeSample
