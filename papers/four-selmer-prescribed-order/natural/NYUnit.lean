import NQLabel
import TauCeti.NumberTheory.Padics.SerreSigns
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic

/-! Unit-square tests over the actual completions of the rationals. -/
open TauCeti
noncomputable section
namespace FourSelmer.Sieve
variable {n m p : ℕ}

theorem two_unit (u : n.Coprime 2) : IsSquare (n:ℚ_[2]) ↔ n%8=1 := by
  have h := PadicInt.isUnit_natCast_of_coprime (p:=2) u.symm
  have a := isSquare_coe_iff_mem_unitsPrincipal_three h.unit
  rw [mem_unitsPrincipal_iff_toZModPow,IsUnit.unit_spec,map_natCast,PadicInt.coe_natCast] at a
  change IsSquare (n:ℚ_[2]) ↔ (n:ZMod 8) = 1 at a
  rw [a,←Nat.cast_one (R:=ZMod 8),ZMod.natCast_eq_natCast_iff]
  rfl

theorem two_units (u : n.Coprime 2) (v : m.Coprime 2) :
    IsSquare ((n:ℚ_[2])*m) ↔ n%8=m%8 := by
  rw [←Nat.cast_mul,two_unit (u.mul_left v)]
  have g := mod_eight v
  change m^2%8=1 at g
  constructor
  · intro t
    have e := (show n*m ≡ 1 [MOD 8] from t).mul_right m
    rw [mul_assoc,←sq,one_mul] at e
    have y := (show m^2 ≡ 1 [MOD 8] from g).mul_left n
    rw [mul_one] at y
    exact y.symm.trans e
  · intro t
    have y := (show n ≡ m [MOD 8] from t).mul_right m
    rw [←sq] at y
    exact y.trans (show m^2 ≡ 1 [MOD 8] from g)

variable [Fact p.Prime]

lemma odd_unit (hp : p≠2) (u : n.Coprime p) :
    IsSquare (n:ℚ_[p]) ↔ legendreSym p n = 1 := by
  have t : ¬(p:ℤ) ∣ (n:ℤ) := by
    exact_mod_cast (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp u.symm
  simpa only [Int.cast_natCast] using TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one hp t

lemma unit_residue (u : n.Coprime p) : ((n:ℤ):ZMod p) ≠ 0 := by
  rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp u.symm

theorem odd_units (hp : p≠2) (u : n.Coprime p) (v : m.Coprime p) :
    IsSquare ((n:ℚ_[p])*m) ↔ (IsSquare (n:ZMod p) ↔ IsSquare (m:ZMod p)) := by
  have a := unit_residue u
  have b := unit_residue v
  have i := legendreSym.eq_one_iff p a
  have j := legendreSym.eq_one_iff p b
  rw [Int.cast_natCast] at i j
  rw [←Nat.cast_mul,odd_unit hp (u.mul_left v),Nat.cast_mul,legendreSym.mul,
    ←i,←j]
  rcases legendreSym.eq_one_or_neg_one p a with r|r <;>
    rcases legendreSym.eq_one_or_neg_one p b with s|s <;> rw [r,s] <;> norm_num

#print axioms two_units
#print axioms odd_units
end FourSelmer.Sieve
