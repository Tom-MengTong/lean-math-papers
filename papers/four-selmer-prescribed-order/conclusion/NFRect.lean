import NFWindow

/-! The natural comparison applies to exactly the same fibres that
already support both sparse conditional laws. No extra exceptional
set is needed for any choice of m, Y, or integer sampling convention. -/
open Finset FourSelmer.Sample Filter Real FourSelmer.Gaussian FourSelmer.Fibers FourSelmer.Together
noncomputable section
namespace FourSelmer.Smith

def Rectangles (W : WeierstrassCurve ℚ) [W.IsElliptic] (c R ε L u v d z X : ℝ)
    (h : ℕ) (P D : Finset ℕ) (x : ℕ → ℕ → Row) (t : ℕ → ℕ) : Prop :=
  ∀ S T, Thick X u P S → Thick X v D T →
    Joint W c R ε d X L h (S ×ˢ T) (fun y => x y.1 y.2) (fun y => t y.1) ∧
    (∃ U : Finset ℕ, U ⊆ S ∧ (U.card:ℝ) ≤ 1/(log X)^z * S.card ∧
      ∀ i ∈ S, i ∉ U → Joint W c R ε d X L h T (x i) (fun _ => t i)) ∧
    (∃ U : Finset ℕ, U ⊆ T ∧ (U.card:ℝ) ≤ 1/(log X)^z * T.card ∧
      ∀ j ∈ T, j ∉ U → Joint W c R ε d X L h S (fun i => x i j) t)

theorem rectangles {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {c R ε L u v d z X : ℝ} {h : ℕ} {P D : Finset ℕ} {x : ℕ → ℕ → Row} {t : ℕ → ℕ}
    (e : Extend W c R ε L h) (a : Family R u v d z X h P D x t) :
    Rectangles W c R ε L u v d z X h P D x t := by
  intro S T p q
  obtain ⟨b,⟨U,f,j,k⟩,⟨V,l,m,n⟩⟩ := a S T p q
  exact ⟨e b,⟨U,f,j,fun _ r s => e (k _ r s)⟩,⟨V,l,m,fun _ r s => e (n _ r s)⟩⟩

#print axioms rectangles
end FourSelmer.Smith
