import PlaceSign
import NormAddress

/-! A target prime is either a unit or a uniformizer. We need the
formula for *arbitrary p-adic units*, including irrational root lifts. -/
open TauCeti FourSelmer.NormGrid
noncomputable section
namespace FourSelmer.Place
variable {p : ℕ} [Fact p.Prime] {u v : ℤ_[p]}

lemma lift_unit (h : PadicInt.toZMod u ≠ 0) : IsUnit u := by
  by_contra hn
  apply h
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod]
  exact hn

lemma lift_nz (h : PadicInt.toZMod u ≠ 0) : (u : ℚ_[p]) ≠ 0 :=
  PadicInt.coe_ne_zero.mpr (lift_unit h).ne_zero

lemma H_units (hp : p ≠ 2) (hu : PadicInt.toZMod u ≠ 0)
    (hv : PadicInt.toZMod v ≠ 0) :
    H p (u:ℚ_[p]) (v:ℚ_[p]) = 1 := by
  rw [H_nonzero (lift_nz hu) (lift_nz hv),
    TauCeti.Padic.hilbertSymbol_formula_of_ne_two hp (α:=0) (β:=0)
      (u:=(lift_unit hu).unit) (v:=(lift_unit hv).unit) (by simp) (by simp)]
  simp

lemma H_target (hp : p ≠ 2) (hu : PadicInt.toZMod u ≠ 0) :
    H p (u:ℚ_[p]) p = chi p (PadicInt.toZMod u) := by
  rw [H_nonzero (lift_nz hu) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero),
    TauCeti.Padic.hilbertSymbol_formula_of_ne_two hp (α:=0) (β:=1)
      (u:=(lift_unit hu).unit) (v:=1) (by simp) (by simp),ch_eq]
  simp

lemma H_unit_nat (hp : p ≠ 2) (hu : PadicInt.toZMod u ≠ 0) {q : ℕ}
    (hq : ¬ p ∣ q) : H p (u:ℚ_[p]) q = 1 := by
  have hv : PadicInt.toZMod (q:ℤ_[p]) ≠ 0 := by
    rw [map_natCast,Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact hq
  simpa only [PadicInt.coe_natCast] using H_units hp hu hv

#print axioms H_target
#print axioms H_unit_nat
end FourSelmer.Place
