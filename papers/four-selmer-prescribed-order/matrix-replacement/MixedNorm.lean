import CasselsRows
/-! The fixed norm point at a single source prime is chosen from
2dS and a alone. Auxiliary norm points will not enter public tests. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p a : ℕ} {l k : ℤ} {ν : Bool} {P Q J : Finset ℕ} {m : List ℕ}

def splitBase (ν : Bool) (k : ℤ) (m : List ℕ) (a : ℕ) :=
  Place.select a (2 * twist m * baseS ν k)

lemma scaled_local (H : Pool8 h Q) (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset)
    [Fact a.Prime] {r : ℚ} (hr : Place.Safe {a} r) :
    (Place.select a (2 * twist m * r)).N = 2 * twist m * r ∧
    ‖((Place.select a (2 * twist m * r)).N:ℚ_[a])/a‖ = 1 := by
  have hi := singleton_subset_iff.mpr ha
  have hb := (Place.common H hm hi (singleton_nonempty _)).1.mul hr.has
  have hM : modulus {a} = a := by simp [modulus]
  rw [hM] at hb
  refine ⟨hb.spec,?_⟩
  have hd : a ∣ modulus {a} := by rw [hM]
  have ht := Place.pool_scale H hm hi hd
  have h8 := H.eight _ (Place.from_tuple hm ha)
  rw [hM] at ht
  rw [hb.spec,Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
    mul_div_right_comm,mul_div_assoc,norm_mul,norm_mul,ht,Place.double_unit (by omega),
    hr.units a (mem_singleton_self _),one_mul,one_mul]

lemma both_safe (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset) (hp : p ∈ P)
    (hs : jacobiSym (p:ℤ) a = 1) (ν : Bool) :
    Place.Safe {a} (baseS ν k) ∧ Place.Safe {a} (leftShift ν l p) := by
  have hi := singleton_subset_iff.mpr (Place.from_tuple hm ha)
  have hn := singleton_nonempty a
  have sg := sign_safe z.pool hi hn ν
  refine ⟨sg.mul (old.haveK _ hi hn),?_⟩
  rw [L_shift,baseP]
  exact ((sg.minus z.pool hi hn).mul (old.haveL _ hi hn)).mul
    (Place.safe_moving (h:=h) ⟨hn,z.pool.basic.restrict hi,
      z.left hp (by simpa using hs)⟩ choices z.pool)

#print axioms scaled_local
#print axioms both_safe
end FourSelmer.Pick
