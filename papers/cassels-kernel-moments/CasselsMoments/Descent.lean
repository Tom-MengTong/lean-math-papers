module

public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Abstract finite descent comparisons. The arithmetic identifications with
Selmer groups, Kummer images and Fisher's filtrations are hypotheses.
-/
namespace CasselsMoments.Descent

/-- Given S₂ → S₄ → I → 0 exact and a surjection I → R whose kernel has
the same size as the first kernel, |S₄| = |S₂| |R|. In the application
both kernels have order four. -/
theorem cardinal_ratio {S₂ S₄ I R : Type*}
    [AddGroup S₂] [AddGroup S₄] [AddGroup I] [AddGroup R]
    [Finite S₂] [Finite S₄] [Finite I] [Finite R]
    (f : S₂ →+ S₄) (g : S₄ →+ I) (q : I →+ R)
    (hexact : f.range = g.ker) (hg : Function.Surjective g)
    (hq : Function.Surjective q) (hker : Nat.card f.ker = Nat.card q.ker) :
    Nat.card S₄ = Nat.card S₂ * Nat.card R := by
  have h₁ := AddSubgroup.card_ker_mul_card_range f
  have h₂ := AddSubgroup.card_ker_mul_card_of_surjective hg
  have h₃ := AddSubgroup.card_ker_mul_card_of_surjective hq
  rw [← h₂, ← h₁, ← h₃, hker, hexact]
  ring

/-- Quantitative comparison under the two dimension identities, the common
rank of the even pairing, and upper and lower bounds on the dual flag.
Here z = log₂ Z and d = dim Sel₂(D), including rational torsion. -/
theorem isogeny_comparison (z d w b₂ b₃ a₁ a₂ a₃ a₄ : ℕ)
    (he : z + 2 = b₃ + a₄) (hd : d + 1 = a₁ + b₂)
    (pair : b₂ + a₃ = b₃ + a₂)
    (h₁ : a₂ ≤ a₁) (h₂ : a₃ ≤ a₂) (h₃ : a₄ ≤ a₃)
    (upper : a₁ ≤ 2 + w) (lower : 2 ≤ a₄) :
    d = z + 1 + (a₁ - a₄) + (a₂ - a₃) ∧
    2 * 2^z ≤ 2^d ∧ 2^d ≤ (2 : ℕ)^(1+2*w) * 2^z := by
  rw [← pow_add, show 2 * 2^z = (2:ℕ)^(z+1) by ring]
  exact ⟨by omega, Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega)⟩

end CasselsMoments.Descent
