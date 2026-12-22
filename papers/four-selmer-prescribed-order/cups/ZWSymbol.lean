import ZWTerm
import PlaceSign
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.LocalSymbol

/-! Conversion at a finite place, including 2, from an actual Weil
cup to the Hilbert symbol of the tangent expression. -/
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open WeierstrassCurve CasselsRelations.Arith
namespace FourSelmer.Bridge
open Delta
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "L" => SeparableClosure ℚ_[p]
local notation "G" => AbsoluteGaloisGroup ℚ_[p]

theorem symbol_iff {a b : K} (i : a ≠ 0) (j : b ≠ 0) :
    brauer (Units.mk0 a i) (Units.mk0 b j) = 0 ↔ Place.H p a b = 1 := by
  rw [brauer,kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one,Place.H_nonzero i j]
  constructor
  · intro e; rw [e];simp
  intro e
  apply Units.ext
  exact Int.cast_injective (α:=ℂ) (by simpa only [Units.val_one,Int.cast_one] using e)

variable {X : WeierstrassCurve ℚ_[p]} [X.IsElliptic]
    {x y : Z1 (AbsoluteGaloisGroup ℚ_[p]) (X.TorsionCoeff 2)} {z : Lift x}
    {A B : CharBit ℚ_[p]} {T : X.TorsionCoeff 2} {nt : T ≠ 0}

def SymbolAt (z : Lift x) (y : Z1 G (X.TorsionCoeff 2)) (v : ℂ) : Prop :=
  ∃ f : Lift x, FromPoint f ∧ (term y f z = 0 ↔ v = 1)

theorem to_symbol {a b l : K}
    (r : Compares z A nt (algebraMap K L l))
    (fixed : ∀ (g : G) (w : X.TorsionCoeff 2), g • w = w)
    (target : ∀ g : G, y.val g = select T (B.bit g))
    (ha : a ≠ 0) (hb : b ≠ 0) (hl : l ≠ 0)
    (i : Carries A (Units.mk0 a ha)) (j : Carries B (Units.mk0 b hb))
    (orth : Place.H p a b = 1) :
    SymbolAt z y (Place.H p l b) := by
  obtain ⟨f,t,h⟩ := Compares.term_at (l:=Units.mk0 l hl) r fixed target i j
    ((symbol_iff ha hb).mpr orth)
  exact ⟨f,t,by rw [h,symbol_iff]⟩

#print axioms symbol_iff
#print axioms to_symbol
end FourSelmer.Bridge
