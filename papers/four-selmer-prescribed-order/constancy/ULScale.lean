import ULPair
import LCLink
import RCAxes

/-! On a retained row the target kills every odd prime of a fixed
or moving coefficient. Otherwise the two right sides have the same
absolute value. At a target prime their valuations are one. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace FourSelmer.Family.Residue
noncomputable section
namespace FourSelmer.Place.Constancy
variable {p h n : ℕ} {J Q : Finset ℕ} {m : List ℕ} {u v : ℚ} {k x y : ℤ}

def Balanced (J : Finset ℕ) (u v : ℚ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → ¬IsSquare (modulus J:ℚ_[p]) →
    Level (u:ℚ_[p]) v (modulus J)

lemma Balanced.minus (f : Balanced J u v) : Balanced J (-u) (-v) := by
  intro p _ hp ns
  rw [Rat.cast_neg,Rat.cast_neg]
  exact (f _ hp ns).minus

lemma odd_unit [Fact p.Prime] (hp : p ≠ 2) (ns : ¬IsSquare (modulus J:ℚ_[p]))
    (h : Linked J x) : ‖(x:ℚ_[p])‖ = 1 := by
  have e : PadicInt.toZMod (x:ℤ_[p]) ≠ 0 := by
    rw [map_intCast]
    exact fun t => ns (h.at_other p hp t)
  simpa only [←PadicInt.norm_coe,PadicInt.coe_intCast] using (PadicInt.isUnit_iff.mp (lift_unit e))

lemma balanced (H : Pool8 h Q) (hm : m ∈ tuples n Q) (hj : J ⊆ m.toFinset)
    (a : Linked J x) (c : Linked J y) :
    Balanced J (2*(twist m:ℚ)*x) (2*(twist m:ℚ)*y) := by
  intro p f hp ns
  have i := odd_unit hp ns a
  have j := odd_unit hp ns c
  push_cast
  constructor
  · rw [norm_mul,norm_mul _ (y:ℚ_[p]),i,j]
  by_cases hd : p ∣ modulus J
  · have he := H.in_tuple hm
    refine .inr ⟨twist m,he.sqfree,?_,?_⟩
    · exact dvd_prod_of_mem (fun q => q) (hj (factor_mem (he.restrict hj) f.out hd))
    have hn : (twist m:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr he.sqfree.ne_zero
    rw [show (2*(twist m:ℚ_[p])*x)/twist m = 2*x by field_simp,norm_mul,double_unit hp,i,one_mul]
  exact .inl (outside_unit hd)

#print axioms balanced
end FourSelmer.Place.Constancy
