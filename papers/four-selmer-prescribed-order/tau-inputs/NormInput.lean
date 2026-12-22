import TauCeti.NumberTheory.HilbertSymbol.Basic
import FamilyModel

/-! Section 4: make the norm test explicit, including the split case. -/
open TauCeti
namespace FourSelmer.Local

theorem tangent_norm {K : Type*} [Field K] (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ ∃ x y : K, (b : K) = x^2 - a * y^2 :=
  hilbertSymbol_eq_one_iff a b

theorem square_target {K : Type*} [Field K] (a : Kˣ) {b : Kˣ} (hb : IsSquare b) :
    hilbertSymbol a b = 1 ∧ ∃ x y : K, (b : K) = x^2 - a * y^2 := by
  have h := hilbertSymbol_eq_one_of_isSquare_right a hb
  exact ⟨h, (tangent_norm a b).mp h⟩

#print axioms tangent_norm
#print axioms square_target
end FourSelmer.Local
