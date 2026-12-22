import NDInherit
import OUEvent

open Finset Real FourSelmer.Gaussian FourSelmer.Sample FourSelmer.Central
noncomputable section
namespace FourSelmer.Together

def Family (R u v d z X : ℝ) (h : ℕ) (P D : Finset ℕ)
    (x : ℕ → ℕ → Row) (t : ℕ → ℕ) : Prop :=
  ∀ S T, Thick X u P S → Thick X v D T →
    Report R d X h (S ×ˢ T) (fun y => x y.1 y.2) (fun y => t y.1) ∧
    (∃ W : Finset ℕ, W ⊆ S ∧ (W.card:ℝ) ≤ 1/(log X)^z * S.card ∧
      ∀ i ∈ S, i ∉ W → Report R d X h T (x i) (fun _ => t i)) ∧
    (∃ W : Finset ℕ, W ⊆ T ∧ (W.card:ℝ) ≤ 1/(log X)^z * T.card ∧
      ∀ j ∈ T, j ∉ W → Report R d X h S (fun i => x i j) t)

theorem on_rectangles {R u v d z X : ℝ} {h : ℕ} {P D : Finset ℕ}
    {x : ℕ → ℕ → Row} {t : ℕ → ℕ} (H : Ready R d X h)
    (W : Everywhere (max R (precision d)) u v z X h P D x t) :
    Family R u v d z X h P D x t := by
  intro S T a b
  obtain ⟨p,⟨U,c,e,f⟩,⟨V,i,j,g⟩⟩ := W S T a b
  exact ⟨assemble H p,⟨U,c,e,fun _ k l => assemble H (f _ k l)⟩,
    ⟨V,i,j,fun _ k l => assemble H (g _ k l)⟩⟩

#print axioms on_rectangles
end FourSelmer.Together
