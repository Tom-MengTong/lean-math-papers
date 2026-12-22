import PYOrigin
import PYColor
import NATransfer

/-! The branch label in Smith II can be recovered without assuming
that the parity was specified in advance. -/
noncomputable section
open Finset Filter FourSelmer.Change FourSelmer.Sieve FourSelmer.Walk
namespace FourSelmer.Reflection

variable {B : ℕ} {g : ℤ → Path} {b : Parity} {c : ℝ}

lemma selects (L : Level B) (desc : ∀ k, k ≠ 0 → Antitone (g k)) (hc : 0 < c)
    (u : Conditional B b (g ∘ value) c) : Witness B g b := by
  intro i j
  obtain ⟨Y,n,w,e⟩ := witness (u i j) hc (fun _ _ k =>
    desc _ (Character.free_row L j k).ne_zero)
  have z := cluster_mem.mp w
  refine ⟨n,cluster_mem.mpr ⟨⟨z.1.1,le_refl _⟩,z.2⟩,?_⟩
  change g (value (row i n)) 0 = (b i).toNat at e
  rw [bit,e]
  cases b i <;> decide

theorem ratio_eq (L : Level B) (desc : ∀ k, k ≠ 0 → Antitone (g k)) (hc : 0 < c)
    (u : Conditional B b (g ∘ value) c) (r : Reverses B g) : ratio B b = 1/2 :=
  (selects L desc hc u).half L r

theorem qualitative (L : Level B) (desc : ∀ k, k ≠ 0 → Antitone (g k))
    (tw : TwistInvariant g) (hc : 0 < c) (u : Conditional B b (g ∘ value) c)
    (r : Reverses B g) : Qualitative g :=
  origin_of_balance L desc tw hc u (ratio_eq L desc hc u r)

#print axioms ratio_eq
#print axioms qualitative
end FourSelmer.Reflection
