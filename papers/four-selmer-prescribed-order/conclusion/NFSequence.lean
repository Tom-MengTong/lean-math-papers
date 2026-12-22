import NFSamples

/-! A concrete sequence of conditioning events with positive denominators
on both sides. The choice of the natural population may vary with X. -/
open Finset Real Filter Topology FourSelmer.Replace FourSelmer.Chart
open FourSelmer.NormGrid FourSelmer.Gaussian FourSelmer.Fibers
open FourSelmer.Pick FourSelmer.Natural FourSelmer.Sample
noncomputable section
namespace FourSelmer.Smith

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {c κ R ε L : ℝ} {r : ℕ}

def plane (r : ℕ) (κ X : ℝ) : Finset (ℕ × ℕ) :=
  let h := height κ X
  PrimeSample.fixed 1 2 r X ×ˢ twists (2*h) (window (classes 8 ∅) h)

def pair (τ : QFinPlaces) (σ : QRealPlace) (i : ℕ × ℕ) : Row :=
  realRow (rational τ σ) false 1 2 i.1 i.2

theorem Range.plane (g : Range W c R ε L) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) :
    ∀ᶠ X : ℝ in atTop, ∀ (τ : QFinPlaces) (σ : QRealPlace),
      Joint W c R ε 0 X L (height κ X) (plane r κ X)
        (pair τ σ) (fun i => width 1 2 i.1) := by
  have t (X : ℝ) (P : Finset ℕ) : Thick X 0 P P := by
    refine ⟨Subset.rfl,?_⟩
    simp
  filter_upwards [g.gap_two hc hk hu le_rfl le_rfl le_rfl le_rfl] with X e τ σ
  exact (e τ σ _ _ (t _ _) (t _ _)).1

def distTV (W : WeierstrassCurve ℚ) [W.IsElliptic] (τ : QFinPlaces) (σ : QRealPlace)
    (r : ℕ) (κ X Y : ℝ) (m : ℕ) (sf : Bool) :=
  V W sf Y m (mass (plane r κ X)) (fun i => pair τ σ i.val)

lemma self (h : ℕ) : centralOrder 0 h h := by simp [centralOrder]

lemma converge {f : ℝ → ℝ}
    (t : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, 0 ≤ 1-f X ∧ 1-f X < ε) :
    Tendsto f atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε b
  filter_upwards [t ε b] with X a
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg a.1]; exact a.2

theorem moving (e : Conclusion W c) (a : 0 ≤ R) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (τ : QFinPlaces) (σ : QRealPlace)
    (Y : ℝ → ℝ) (m : ℝ → ℕ) (sf : ℝ → Bool)
    (u : Tendsto Y atTop atTop)
    (v : ∀ᶠ X in atTop, allowed c (Y X) (m X) ∧ centralOrder R (height κ X) (m X)) :
    Tendsto (fun X => distTV W τ σ r κ X (Y X) (m X) (sf X)) atTop (𝓝 1) := by
  apply converge
  intro ε b
  obtain ⟨L,x⟩ := e.extend a b
  have g : Range W c R ε L := ⟨e,a,x⟩
  filter_upwards [g.plane hc hk hu,u.eventually (eventually_ge_atTop L),v] with X f t q
  have j := (f τ σ).uniform _ q.2 _ t q.1 (sf X)
  exact ⟨j.nonneg,j.close⟩

theorem diagonal (e : Conclusion W c) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (τ : QFinPlaces) (σ : QRealPlace)
    (sf : ℝ → Bool) :
    Tendsto (fun X => distTV W τ σ r κ X (high (height κ X)) (height κ X) (sf X))
      atTop (𝓝 1) := by
  refine moving e (le_refl 0) hc hk hu τ σ _ _ sf (high_tends.comp (height_tends hk)) ?_
  filter_upwards [(height_tends hk).eventually (cover e.pos (le_refl 0))] with X z
  exact ⟨z _ (high_exact _).ge _ (self _),self _⟩

#print axioms moving
#print axioms diagonal
end FourSelmer.Smith
