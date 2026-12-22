import BranchUnits
import SplitDen
import SplitRoots

/-! The odd split Hilbert product for a rational norm element,
with the embedding fixed at every split place before varying the target.
The dyadic factor is separate and is 1 on the admissible targets. -/
open Finset FourSelmer.Short FourSelmer.Short.Polar FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
open scoped Classical
variable {A U p q : ℕ} {d : Short.Local A U} (a : Reduced d)

lemma SplitAt.sign (h : SplitAt A p) : jacobiSym (A:ℤ) p = 1 := by
  let : Fact p.Prime := ⟨h.1⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym p,legendreSym,Int.cast_natCast]
  exact (quadraticChar_one_iff_isSquare h.2.2.1).mpr h.2.2.2

variable (b : Choices)
def root (h : SplitAt A p) : letI : Fact p.Prime := ⟨h.1⟩; ℤ_[p] :=
  letI : Fact p.Prime := ⟨h.1⟩
  (lift_root h.2.1 h.2.2.1 (b.sq _ _ h.1 h.sign)).choose

lemma root_sq (h : SplitAt A p) :
    letI : Fact p.Prime := ⟨h.1⟩; root b h ^ 2 = A := by
  let : Fact p.Prime := ⟨h.1⟩
  exact (lift_root h.2.1 h.2.2.1 (b.sq _ _ h.1 h.sign)).choose_spec.1

lemma root_res (h : SplitAt A p) :
    letI : Fact p.Prime := ⟨h.1⟩; PadicInt.toZMod (root b h) = b.atPrime A p := by
  let : Fact p.Prime := ⟨h.1⟩
  exact (lift_root h.2.1 h.2.2.1 (b.sq _ _ h.1 h.sign)).choose_spec.2

def factor (q p : ℕ) : ℂ :=
  if h : SplitAt A p then
    letI : Fact p.Prime := ⟨h.1⟩
    H p ((entry a (root b h) : ℚ_[p]) / a.z) q
  else 1

def T (q : ℕ) : ℂ := ∏ᶠ p : ℕ, factor a b q p

lemma factor_pm (hq : q ≠ 0) (p : ℕ) :
    factor a b q p = 1 ∨ factor a b q p = -1 := by
  unfold factor
  split
  · next h =>
    let : Fact p.Prime := ⟨h.1⟩
    exact H_pm (div_ne_zero (entry_ne a (root_sq b h)) (Nat.cast_ne_zero.mpr a.pos.ne'))
      (Nat.cast_ne_zero.mpr hq)
  · exact .inl rfl

lemma at_target (h : SplitAt A q) (hu : (U:ZMod q) ≠ 0) (hz : ¬q ∣ a.z) :
    factor a b q q = chi q (plus a (b.atPrime A q)) * jac q a.z := by
  let : Fact q.Prime := ⟨h.1⟩
  have he : PadicInt.toZMod (entry a (root b h)) = plus a (b.atPrime A q) := by
    rw [residue,root_res]
  have hu' : PadicInt.toZMod (entry a (root b h)) ≠ 0 := by
    rw [he]
    exact plus_ne a (b.sq A q h.1 h.sign) hu (mt (CharP.cast_eq_zero_iff (ZMod q) q _).mp hz)
  rw [factor,dite_eq_left h]
  rw [H_div _ (Nat.cast_ne_zero.mpr a.pos.ne') (Nat.cast_ne_zero.mpr h.1.ne_zero),
    H_target h.2.1 hu',he,H_target_nat h.2.1 hz]

#print axioms at_target
end
end FourSelmer.Place
