import MultProduct
import NormValue

/-! Recover the finite symbol used by the bilinear estimate from
the product of actual local symbols. The residue of the same
global solution is retained on all ramified targets. -/
open Finset FourSelmer.Short FourSelmer.Short.Polar FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {A U p q : ℕ} {d : Short.Local A U} (a : Reduced d) (b : Choices)

lemma jac_two (hq : q % 8 = 1) : jac q 2 = 1 := by
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  rw [jac,symbol,Nat.cast_ofNat,jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight,
    ite_eq_right (show q % 2 ≠ 0 by omega),ite_eq_left (Or.inl hq),Int.cast_one]

theorem at_split (hb : d.r = b.atPrime A)
    (hq : q % 4 = 1) (h : SplitAt A q) (h₂ : jac q 2 = 1)
    (hu : ¬q ∣ U) (hz : ¬q ∣ a.z) :
    T a b q = readNorm a d (b.atPrime A q) := by
  let : Fact q.Prime := ⟨h.1⟩
  have hc := (h.1.coprime_iff_not_dvd.mpr hz).symm
  rw [T_factor a b hb hq h.1 h₂ hu hz,
    at_target a b h (mt (CharP.cast_eq_zero_iff (ZMod q) q _).mp hu) hz,
    readNorm,mul_mul_mul_comm,jac_sq hc,mul_one]

theorem at_ramified (hb : d.r = b.atPrime A)
    (hq : q % 4 = 1) (pq : q.Prime) (h₂ : jac q 2 = 1) (h : q ∣ A) :
    T a b q = jac q (mark a d) * jac q a.z := by
  let : Fact q.Prime := ⟨pq⟩
  have hu : ¬q ∣ U := fun e => pq.not_dvd_one (by
    have hh := Nat.dvd_gcd h e
    rwa [d.cop.gcd_eq_one] at hh)
  have hs : ¬SplitAt A q := fun he => he.2.2.1 ((CharP.cast_eq_zero_iff (ZMod q) q A).mpr h)
  rw [T_factor a b hb hq pq h₂ hu (fun hz => denom_coprime a hz h),
    factor,dite_eq_right hs,one_mul]

theorem T_value (hb : d.r = b.atPrime A)
    (hq : q % 4 = 1) (pq : q.Prime)
    (f : Test q A U (b.atPrime A q)) (hd : b.atPrime A q ≠ 0) (hz : ¬q ∣ a.z) :
    T a b q = value d (b.atPrime A q) := by
  let : Fact q.Prime := ⟨pq⟩
  have ha : (A:ZMod q) ≠ 0 := f.root ▸ pow_ne_zero _ hd
  have hs := split_of_root (by omega : q ≠ 2) ha f.root
  rw [at_split a b hb hq hs (f.split 2 Nat.prime_two (dvd_mul_right _ _))
      (mt (CharP.cast_eq_zero_iff (ZMod q) q _).mpr f.unit) hz,
    value_eq d f hd a hz]

#print axioms at_ramified
#print axioms T_value
end
end FourSelmer.Place
