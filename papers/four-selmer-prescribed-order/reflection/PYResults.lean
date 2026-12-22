import PYReduce
import PYUniform
import PYParity
import NHResults

/-! Specializing the character theorem only. The sign change on actual
curves supplies the zero-path limit that the two-input proof imports. -/
noncomputable section
open Filter Topology FourSelmer.Smith FourSelmer.Twist FourSelmer.Pick
open FourSelmer.Natural FourSelmer.Gaussian FourSelmer.Fibers FourSelmer.Sample
namespace FourSelmer.Completions
variable {W : WeierstrassCurve ℚ} [W.IsElliptic]

theorem zero_path (s : SecondEstimate W) : First W := by
  intro h
  obtain ⟨B,L,t,r⟩ := Signed.reversing_smith W h
  rw [zero_weight]
  exact origin_from_reversal W s h L t r

/-- A single level of Smith II suffices. The level depends only on the
Weierstrass model, not on the additional primes used in descent. -/
theorem single_level (h : Good W) (u : PerTuple W h) :
    ∃ c, Smith.Conclusion W c ∧
      (∀ R ε, 0 ≤ R → 0 < ε → ∃ L, Smith.Range W c R ε L) ∧
      ∀ (r : ℕ) (κ : ℝ), (r=3 ∨ r=5) → 0 < κ → κ ≤ (10:ℝ)^(-6:ℤ) →
      Contrast W r κ (fun X => high (height κ X)) (height κ) ∧
      ∀ (R : ℝ) (Y : ℝ → ℝ) (n : ℝ → ℕ), 0 ≤ R → Tendsto Y atTop atTop →
        (∀ᶠ X in atTop, allowed c (Y X) (n X) ∧ centralOrder R (height κ X) (n X)) →
          Contrast W r κ Y n := by
  obtain ⟨B,L,_,r⟩ := Signed.reversing_smith W h
  obtain ⟨v,d⟩ := integer_at_base W L r h ((Smith.uniform W h).mp u)
  have e := d.real
  refine ⟨_,e,fun R ε a b => ?_,fun r κ hr hk hu =>
    ⟨?_,fun _ Y n hR => compare e hR hr hk hu Y n⟩⟩
  · obtain ⟨m,z⟩ := e.extend a b
    exact ⟨m,e,a,z⟩
  refine compare e (le_refl 0) hr hk hu _ _ (high_tends.comp (height_tends hk)) ?_
  filter_upwards [(height_tends hk).eventually (cover e.pos (le_refl 0))] with X z
  exact ⟨z _ (high_exact _).ge _ (Smith.self _),Smith.self _⟩

theorem one_input (h : Good W) (b : SecondEstimate W) :
    ∃ c, Smith.Conclusion W c ∧
      (∀ R ε, 0 ≤ R → 0 < ε → ∃ L, Smith.Range W c R ε L) ∧
      ∀ (r : ℕ) (κ : ℝ), (r=3 ∨ r=5) → 0 < κ → κ ≤ (10:ℝ)^(-6:ℤ) →
      Contrast W r κ (fun X => high (height κ X)) (height κ) ∧
      ∀ (R : ℝ) (Y : ℝ → ℝ) (n : ℝ → ℕ), 0 ≤ R → Tendsto Y atTop atTop →
        (∀ᶠ X in atTop, allowed c (Y X) (n X) ∧ centralOrder R (height κ X) (n X)) →
          Contrast W r κ Y n := single_level h ((Smith.uniform W h).mpr (at_base W b h))

#print axioms zero_path
#print axioms single_level
#print axioms one_input
end FourSelmer.Completions
