import NHUniform

/-! Sparse results on the number-field Selmer groups, without
quantification over any choice of local embeddings in the inputs. -/
open Finset Filter Real FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Gaussian FourSelmer.Fibers FourSelmer.Pick FourSelmer.PrimeSample
noncomputable section
namespace FourSelmer.Completions

structure Conclusions (R u v d z s C X : ℝ) (h : ℕ) (P Q : Finset ℕ)
    (l k : ℤ) (ν : Bool) : Prop where
  matrices : Stable P Q l k ν h (C/(log X)^s)
  weighted : Estimate P Q l k ν h (C/(log X)^s)
  laws : Together.Family R u v d z X h P (twists (2*h) Q) (canonical ν l k) (width l k)

variable {B : Finset ℕ} {a b r : ℕ} {κ R u v d z s C X : ℝ} {h : ℕ}
  {P Q : Finset ℕ} {l k : ℤ} {ν : Bool}

theorem record (f : Simultaneous P Q l k ν h (C/(log X)^s))
    (g : Laws R u v d z X h P Q l k ν) : Conclusions R u v d z s C X h P Q l k ν :=
  ⟨f.1,f.2,sparse g⟩

theorem Conclusions.extend {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {c ε L : ℝ} (e : Conclusions R u v d z s C X h P Q l k ν)
    (w : Smith.Extend W c R ε L h) :
    Smith.Rectangles W c R ε L u v d z X h P (twists (2*h) Q)
      (canonical ν l k) (width l k) :=
  Smith.rectangles w e.laws

theorem fixed (f : FixedChoice a b) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Conclusions R u v d z s C X h (PrimeSample.fixed a b r X) (pool (odd_support f.shift.odd) h) a b false := by
  obtain ⟨C,hC,H⟩ := fixed_estimates f hc hk hu s
  refine ⟨C,hC,?_⟩
  filter_upwards [H,fixed_distributions f hc hk hu hR h1 h2 hd hz] with X e g
  exact record e g

theorem center (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ k : ℕ in atTop, Center B k →
      let h := height κ k
      Conclusions R u v d z s C k h (PrimeSample.center B r k) (pool hb h) (-1) k true := by
  obtain ⟨C,hC,H⟩ := center_estimates hb hc hk hu s
  refine ⟨C,hC,?_⟩
  filter_upwards [H,center_distributions hb hc hk hu hR h1 h2 hd hz] with k e g
  intro H
  exact record (e H) (g H)

theorem powers (hb : Odd b) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ m : ℕ in atTop,
      let k := b*2^m
      let h := height κ k
      Conclusions R u v d z s C k h (PrimeSample.center b.primeFactors r k) (pool (odd_support hb) h) (-1) k true := by
  obtain ⟨C,hC,H⟩ := powers_estimates hb hc hk hu s
  refine ⟨C,hC,?_⟩
  filter_upwards [H,powers_distributions hb hc hk hu hR h1 h2 hd hz] with m e g
  exact record e g

theorem gap_two (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (hd : 0 ≤ d) (hz : 0 ≤ z) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Conclusions R u v d z s C X h (PrimeSample.fixed 1 2 r X) (window (classes 8 ∅) h) 1 2 false := by
  obtain ⟨C,hC,H⟩ := gap_two_estimates hc hk hu s
  refine ⟨C,hC,?_⟩
  filter_upwards [H,gap_two_distributions hc hk hu hR h1 h2 hd hz] with X e g
  exact record e g

#print axioms gap_two
#print axioms fixed
#print axioms center
#print axioms powers
end FourSelmer.Completions
