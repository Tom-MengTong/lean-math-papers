import TTSize

/-! Lower bound for the full pure dimension on every row. Equality
detects exactly the local hypothesis, with no pairing comparison. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} [(model ν l k p (twist m)).IsElliptic]
  (z : Scope P Q l k h) (hm : m ∈ tuples (n+1) Q)
  (s : RowSize l k p (twist m)) (R : LinkedRow l k p m)
include z hm s R

theorem localL_size :
    LocalL τ σ ν l k p m ↔
    Nat.card (Two (model ν l k p (twist m)) τ σ) ≤
      4 * Nat.card (markedSet τ σ ν l k p (twist m)) := by
  obtain ⟨_,t⟩ := s.pivotal ν
  exact (localL_iff z hm s R t).trans (t.cover_iff s)

theorem marked_order :
    Nat.card (markedSet τ σ ν l k p (twist m)) =
      2^(dimensions τ σ ν l k p (twist m)).1 := by
  let d := lay (n+1) (width l k p) p (affineValue l k p) m 0
  have a : Aligned (width l k p) p (affineValue l k p) m d := laid_out _
  obtain ⟨f⟩ := LinkedRow.atlas (τ:=τ) (σ:=σ) (ν:=ν) z hm s R a
  have u : Nat.card (markedSet τ σ ν l k p (twist m)) = 2^(d.a+d.b) := by
    rw [←Nat.card_congr (Atlas.classes z.pool hm s a f)]
    simp only [Space,Flip.F,Nat.card_prod,Nat.card_fun,Nat.card_zmod,Nat.card_fin,pow_add]
  rw [dimensions,dite_eq_left (s.nonsingular ν),u,Nat.log_pow (by decide : 1 < 2)]

theorem actual_dimension :
    let a := (dimensions τ σ ν l k p (twist m)).1
    let b := (realRow (rational τ σ) ν l k p (twist m)).r
    a ≤ b ∧ (LocalL τ σ ν l k p m ↔ a = b) := by
  intro a b
  have et : Nat.card (Two (model ν l k p (twist m)) τ σ) = 2^(b+2) :=
    s.two_order ν τ σ
  have ew : 4 * Nat.card (markedSet τ σ ν l k p (twist m)) = 2^(a+2) := by
    rw [marked_order z hm s R,pow_add _ a,mul_comm]
    rfl
  have := s.finite_two ν τ σ
  have hz := Nat.card_le_card_of_injective _ (s.translates ν τ σ)
  rw [Nat.card_prod,s.part,mul_comm,ew,et,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hz
  rw [localL_size z hm s R,et,ew,Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  omega

#print axioms localL_size
#print axioms marked_order
#print axioms actual_dimension
end FourSelmer.Pick
