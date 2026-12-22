import AltLaw
import Mathlib.FieldTheory.Finiteness

/-! Section 8: bound the probability of killing any one vector by encoding
a freely chosen vector with one additional bit. -/
open Matrix Module Finset
noncomputable section
namespace FourSelmer.Flip
abbrev Vec (r : ℕ) := Fin r → F
variable {r : ℕ}

def perturb (A : Al r) (e v : Vec r) : Al r :=
  ⟨A.val + (vecMulVec e v + vecMulVec v e), by
    constructor
    · ext i j
      change A.val j i + (e j * v i + v j * e i) = A.val i j + (e i * v j + v i * e j)
      rw [A.property.1.apply]
      ring
    · intro i
      change A.val i i + (e i * v i + v i * e i) = 0
      rw [A.property.2 i, zero_add]
      rw [mul_comm (e i), twice]⟩

lemma action (A : Al r) {e x : Vec r} (he : e ⬝ᵥ x = 1) (hx : A.val *ᵥ x = 0)
    (v : Vec r) : (perturb A e v).val *ᵥ x = (v ⬝ᵥ x) • e + v := by
  simp only [perturb, add_mulVec, hx, zero_add, vecMulVec_mulVec, he]
  ext i
  simp [mul_comm]

abbrev kills (x : Vec r) := {A : Al r // A.val *ᵥ x = 0}

lemma kills_bound {x : Vec r} (hx : x ≠ 0) :
    Nat.card (kills x) * 2^r ≤ Nat.card (Al r) * 2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let e : Vec r := Pi.single i 1
  have he : e ⬝ᵥ x = 1 := by
    have hi' : x i = 1 := (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ hi
    simp [e, hi']
  let encode : kills x × Vec r → Al r × F :=
    fun u => (perturb u.1.val e u.2, u.2 ⬝ᵥ x)
  have hin : Function.Injective encode := by
    rintro ⟨⟨A,hA⟩,v⟩ ⟨⟨B,hB⟩,w⟩ h
    have h₁ : perturb A e v = perturb B e w := congrArg Prod.fst h
    have h₂ : v ⬝ᵥ x = w ⬝ᵥ x := congrArg Prod.snd h
    have hv := action A he hA v
    rw [h₁, action B he hB, h₂] at hv
    have hw := add_left_cancel hv
    subst w
    have hab : A = B := Subtype.ext (add_right_cancel (congrArg Subtype.val h₁))
    subst B; rfl
  have h := Nat.card_le_card_of_injective encode hin
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod] at h
  exact h

#print axioms kills_bound
end FourSelmer.Flip
