import FormLaw
import CountType
import Mathlib.Algebra.Module.Torsion.Basic

open Module LinearMap FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.GroupType

lemma degree {A : Type} [AddCommGroup A] [Module F A]
    {n : ℕ} (h : Nat.card A = 2^n) : finrank F A = n := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [h];positivity)
  rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod] at h
  exact (pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)).mp h

abbrev doubles (G : Type) [AddCommGroup G] := (nsmulAddMonoidHom 2 : G →+ G).range

abbrev doubleModule {G : Type} [AddCommGroup G] (h : ∀ x : G, (4:ℕ) • x = 0) : Module F (doubles G) := AddCommGroup.zmodModule (n:=2) (by
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change (2:ℕ) • ((2:ℕ) • x) = 0
    rw [← mul_smul]
    exact h x)

def doubleDim {G : Type} [AddCommGroup G] (h : ∀ x : G, (4:ℕ) • x = 0) : ℕ :=
  letI := doubleModule h
  finrank F (doubles G)

theorem double_index {G : Type} [AddCommGroup G] {a j : ℕ}
    (h : ∀ x : G, (4:ℕ) • x = 0) (e : Nonempty (G ≃+ shape a j)) :
    doubleDim h = j := by
  unfold doubleDim
  let := doubleModule h
  obtain ⟨e⟩ := e
  apply degree
  exact twice_count e

theorem parity_radical {A : Type} [AddCommGroup A] [Module F A]
    (V : forms F A) {r j : ℕ}
    (ha : Nat.card A = 2^(r+2)) (hk : Nat.card (ker V.val) = 4 * 2^j) :
    j % 2 = r % 2 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [ha];positivity)
  let b := Module.finBasis F A
  have hh := parity_nul (matrices b V).property
  rw [← kernel_dim b V, degree ha] at hh
  rw [show 4 = (2:ℕ)^2 by decide,← pow_add] at hk
  have hx : finrank F (ker V.val) = 2+j := degree hk
  omega

#print axioms double_index
#print axioms parity_radical
end FourSelmer.GroupType
