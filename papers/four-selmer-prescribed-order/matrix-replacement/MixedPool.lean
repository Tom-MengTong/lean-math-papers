import MixedLaw
import TangentPool
import InsertFacts
/-! The support of an admissible right column forces local squareness
at the inert primes that divide the affine value. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace
namespace FourSelmer.Place
noncomputable section
variable {n h a p U : ℕ} {J Q : Finset ℕ} {m : List ℕ} {R : ℚ}
    (H : Pool8 h Q) (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset) (hj : J ⊆ m.toFinset)

lemma square_of_one [Fact p.Prime] (hp : p ≠ 2) (hs : jacobiSym (U:ℤ) p = 1) :
    IsSquare (U:ℚ_[p]) := by
  have hq := (Fact.out : p.Prime)
  have ht := ((ZMod.isUnit_iff_coprime _ _).mpr (coprime_of_one hq hs)).ne_zero
  have e := split_of_root hp ht (choices.sq _ _ hq hs)
  exact ⟨_,by rw [←sq,root_field choices e]⟩

include H hm ha hj

lemma target_square_other [Fact a.Prime] (he : a ∉ J) :
    IsSquare (modulus J:ℚ_[a]) := by
  have h4 := (H.in_tuple hm _ ha).2.1
  apply square_of_one (by omega)
  exact product_symbol fun q hq => H.together hm (List.mem_toFinset.mp (hj hq))
    (List.mem_toFinset.mp ha) (by rintro rfl; exact he hq)

lemma target_square_remove [Fact a.Prime] (he : a ∈ J) :
    IsSquare ((modulus J / a : ℕ):ℚ_[a]) := by
  have hu : modulus J = a * modulus (J.erase a) := (mul_prod_erase J (fun q => q) he).symm
  rw [hu,Nat.mul_div_cancel_left _ (Fact.out : a.Prime).pos]
  exact target_square_other H hm ha ((erase_subset _ _).trans hj) (notMem_erase _ _)

theorem mixed_away (g : Eligible J U)
    (hR : R = 2 * twist m * U ∨ R = -(2 * twist m * U)) :
    Away a (modulus J) R := by
  have te := pool_target H hm (singleton_subset_iff.mpr ha) hj
  rw [show modulus {a} = a by simp [modulus]] at te
  refine ⟨te,fun p inst hp ns => ?_⟩
  have he : ¬p ∣ twist m := by
    intro hd
    have h' := factor_mem (H.in_tuple hm) inst.out hd
    by_cases hh : p = a
    · subst p; exact ns (by rw [CharP.cast_eq_zero (ZMod a) a]; exact IsSquare.zero)
    have t := H.together hm (List.mem_toFinset.mp ha) (List.mem_toFinset.mp h') (Ne.symm hh)
    exact ns ⟨_,by rw [←sq,choices.sq a p inst.out t]⟩
  by_cases hd : p ∣ U
  · exact Or.inr (square_of_one hp (g.conditions.onOther ((H.in_tuple hm).restrict hj) g.odd p
      (Nat.mem_primeFactors.mpr ⟨inst.out,hd,g.free.ne_zero⟩)))
  left
  have hb : ‖(2:ℚ_[p]) * twist m * U‖ = 1 := by
    rw [norm_mul,norm_mul,outside_unit he,outside_unit hd,double_unit hp,one_mul,one_mul]
  rcases hR with e|e
  · rw [e]; push_cast; exact hb
  · rw [e]; push_cast; rw [norm_neg]; exact hb

#print axioms mixed_away
#print axioms target_square_remove
end
end FourSelmer.Place
