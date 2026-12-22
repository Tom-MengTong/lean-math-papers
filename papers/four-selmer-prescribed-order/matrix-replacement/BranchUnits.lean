import PadicLift

/-! At an odd split place the two integral numerators cannot both
vanish after reduction. When the chosen one vanishes, evaluate via
its conjugate and the norm rather than dividing by a zero residue. -/
open FourSelmer.Short FourSelmer.Short.Polar FourSelmer.NormGrid
noncomputable section
namespace FourSelmer.Place
variable {A U p q : ℕ} {d : Short.Local A U} (a : Reduced d)
  [Fact p.Prime] {r : ℤ_[p]}

def entry (r : ℤ_[p]) : ℤ_[p] := a.x + r*a.y

lemma residue (r : ℤ_[p]) :
    PadicInt.toZMod (entry a r) = plus a (PadicInt.toZMod r) := by
  simp [entry,plus]

lemma conjugate_unit (hp : p ≠ 2) (hr : PadicInt.toZMod r ≠ 0)
    (hz : PadicInt.toZMod (entry a r) = 0) :
    PadicInt.toZMod (entry a (-r)) ≠ 0 := by
  intro hv
  rw [residue] at hz
  rw [residue,map_neg] at hv
  unfold plus at hz hv
  have hh : (2:ZMod p) ≠ 0 := by
    have hh := (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two |>.mpr hp)
    simpa using (mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hh)
  have hy : (2:ZMod p)*PadicInt.toZMod r*a.y = 0 := by
    rw [show (2:ZMod p)*PadicInt.toZMod r*a.y =
      (a.x + PadicInt.toZMod r*a.y) - (a.x + -PadicInt.toZMod r*a.y) by ring,
      hz,hv,sub_zero]
  have he := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero hh hr)
  rw [he,mul_zero,add_zero] at hz
  exact together a hz he

lemma entry_norm (hr : r^2 = A) :
    (entry a r : ℚ_[p]) * (entry a (-r) : ℚ_[p]) = (U:ℚ_[p])*a.z^2 := by
  have he : entry a r * entry a (-r) = (U:ℤ_[p])*a.z^2 := by
    unfold entry
    rw [neg_mul,←sub_eq_add_neg,←sq_sub_sq,mul_pow,hr]
    exact_mod_cast a.eq
  exact congrArg (fun t : ℤ_[p] => (t:ℚ_[p])) he

lemma entry_ne (hr : r^2 = A) : (entry a r : ℚ_[p]) ≠ 0 := by
  have hn : (U:ℚ_[p])*a.z^2 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr d.freeU.ne_zero)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr a.pos.ne'))
  rw [←entry_norm a hr] at hn
  exact left_ne_zero_of_mul hn

lemma entry_mark (hp : p ≠ 2) (hr : r^2 = A) (hr' : PadicInt.toZMod r ≠ 0)
    (hz : PadicInt.toZMod (entry a r) = 0) (hc : ¬p ∣ q) :
    H p (entry a r) q = H p U q := by
  have he := H_unit_nat hp (conjugate_unit a hp hr' hz) hc
  have hs : H p ((a.z:ℚ_[p])^2) q = 1 :=
    H_square_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr a.pos.ne'))
      (Nat.cast_ne_zero.mpr (fun e => hc (by rw [e]; exact dvd_zero _))) ⟨_,sq _⟩
  calc
    _ = H p (entry a r) q * H p (entry a (-r)) q := by rw [he,mul_one]
    _ = _ := by rw [←H_mul,entry_norm a hr,H_mul,hs,mul_one]

#print axioms entry_mark
end FourSelmer.Place
