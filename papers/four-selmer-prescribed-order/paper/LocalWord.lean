import Singleton
import SplitNorm
import Mathlib.Data.ZMod.Basic

/-! Give the switch of a singleton from actual split coordinates.
The spectator may include the second source, the residue classes at
all other primes, and a label. In particular A and B need not differ. -/
namespace FourSelmer.Replace
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {Y Q R : Type} {k : ℕ} {s : Slot k → Q}

theorem splitChar_le (δ : F) (z : F × F) : ‖splitChar δ z‖ ≤ 1 := by
  unfold splitChar
  by_cases h : first δ z = 0
  · simp [h]
  rcases quadraticChar_dichotomy h with h|h <;> simp [h]

theorem two_character_bound {G : Type} [Field G] [Fintype G] [DecidableEq G]
    {c : ℂ} (hc : ‖c‖ ≤ 1) (δ : F) (δ' : G) (u : F × F) (v : G × G) :
    ‖c * splitChar δ u * splitChar δ' v‖ ≤ 1 := by
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (splitChar_le _ _)).trans ((mul_le_of_le_one_right (norm_nonneg _) (splitChar_le _ _)).trans hc)

/-- Given an invertible coordinate chart at the singleton, the density
and all unselected characters may be arbitrary functions of the norm
and spectator. The selected character is a product with one split sign. -/
theorem split_switch {δ A : F} (hδ : δ ≠ 0) (h2 : (2:F) ≠ 0) (h : δ^2 = A)
    (hF : ringChar F ≠ 2) {i : Slot k} (hi : ∀ j, s j = s i → j = i)
    (E : R ≃ (F × F) × Y) {b : R → ℝ} {χ : Q → R → ℂ}
    (m : F → Y → ℝ) (c : Q → F → Y → ℂ)
    (hb : ∀ r, b r = m (form A (E r).1) (E r).2)
    (h1 : ∀ r, χ (s i) r = c (s i) (form A (E r).1) (E r).2 * splitChar δ (E r).1)
    (hrest : ∀ j, s j ≠ s i → ∀ r, χ (s j) r = c (s j) (form A (E r).1) (E r).2) :
    switches s b χ := by
  obtain ⟨e,he,hs⟩ := norm_switch hδ h2 h hF
  let τ := E.trans ((e.prodCongr (Equiv.refl Y)).trans E.symm)
  have heq (r : R) : E (τ r) = (e (E r).1, (E r).2) := E.apply_symm_apply _
  refine ⟨i,τ,hi,?_,?_,?_⟩
  · intro r
    rw [hb,hb r,heq]
    simp only [he]
  · intro r
    rw [h1,h1 r,heq]
    simp only [he,hs,mul_neg]
  · intro j hj r
    rw [hrest j hj,hrest j hj r,heq]
    simp only [he]

/-- Separate a prime component of both coordinates, using CRT on the
original coordinates, before applying the split-norm automorphism. -/
def pairCRT {p m : ℕ} (h : Nat.Coprime p m) :
    (ZMod (p*m) × ZMod (p*m)) × Y ≃ (ZMod p × ZMod p) × ((ZMod m × ZMod m) × Y) :=
  let e := (ZMod.chineseRemainder h).toEquiv
  (((e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)).prodCongr (Equiv.refl Y)).trans
    (Equiv.prodAssoc _ _ _)

theorem pairCRT_apply {p m : ℕ} (h : Nat.Coprime p m)
    (x y : ZMod (p*m)) (z : Y) :
    pairCRT h ((x,y),z) =
      (((ZMod.chineseRemainder h x).1,(ZMod.chineseRemainder h y).1),
        (((ZMod.chineseRemainder h x).2,(ZMod.chineseRemainder h y).2),z)) := rfl

#print axioms split_switch
#print axioms pairCRT_apply
#print axioms two_character_bound
end
end FourSelmer.Replace
