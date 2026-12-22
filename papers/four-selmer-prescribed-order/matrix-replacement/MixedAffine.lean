import CasselsRows
import MixedRamEval
/-! Explicit residue P/S at the source prime. It is unchanged when p
is replaced by p modulo the source and avoids 1 on overlaps. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p a : ℕ} {l k : ℤ} {ν : Bool} {P Q J : Finset ℕ} {m : List ℕ}
    [Fact a.Prime]

def coordP (l : ℤ) (p : ℕ) := -l*(p:ℤ)
def relP (l k : ℤ) (p a : ℕ) [Fact a.Prime] : ZMod a :=
  (coordP l p:ZMod a)/(k:ZMod a)

lemma rel_mod (l k : ℤ) (p : ℕ) : relP l k (p%a) a = relP l k p a := by
  simp [relP,coordP]

lemma k_nonzero (old : Place.Old Q l k) (ha : a ∈ Q) : (k:ZMod a) ≠ 0 := by
  have hs := (old.haveK _ (singleton_subset_iff.mpr ha) (singleton_nonempty a)).units a
    (mem_singleton_self _)
  rw [Rat.cast_intCast] at hs
  simpa only [map_intCast] using (Place.unit_red
    (u:=(k:ℤ_[a])) (by rwa [PadicInt.coe_intCast]))

lemma rel_ne (hk : (k:ZMod a) ≠ 0) (pos : 0 < l*(p:ℤ)+k)
    (hy : Eligible J (affineValue l k p)) (ha : a ∈ J) : relP l k p a ≠ 1 := by
  have he : (affineValue l k p:ℤ) = l*(p:ℤ)+k := Int.toNat_of_nonneg pos.le
  have hn := ((ZMod.isUnit_iff_coprime _ _).mpr
    (coprime_of_one (Fact.out : a.Prime) (hy.conditions.onSource _ ha))).ne_zero
  intro hr
  have ht := (div_eq_one_iff_eq hk).mp hr
  rw [coordP,Int.cast_mul,Int.cast_neg,Int.cast_natCast] at ht
  apply hn
  rw [←Int.cast_natCast,he,Int.cast_add,Int.cast_mul,Int.cast_natCast,← ht]
  ring

lemma scaled_integer (m : List ℕ) (ν : Bool) (k : ℤ) (p : ℕ) [Fact p.Prime] :
    ‖((2 * (twist m:ℚ) * baseS ν k:ℚ):ℚ_[p])‖ ≤ 1 := by
  have h (u : ℤ) : ‖((2 * (twist m:ℚ) * u:ℚ):ℚ_[p])‖ ≤ 1 := by
    have t := Padic.norm_int_le_one (p:=p) (2*(twist m:ℤ)*u)
    push_cast at t ⊢
    exact t
  cases ν
  · simpa [baseS,unitSign] using h (-k)
  · simpa [baseS,unitSign] using h k

#print axioms rel_mod
#print axioms rel_ne
#print axioms scaled_integer
end FourSelmer.Pick
