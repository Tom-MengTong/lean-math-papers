import LCLink

/-! A uniform integral local criterion, including 2, old primes,
twisting primes, and arbitrary depths at the remaining odd primes. -/
open Finset FourSelmer.Place FourSelmer.NormGrid FourSelmer.Replace
noncomputable section
namespace FourSelmer.Family.Residue
variable {n h : ℕ} {I Q : Finset ℕ} {m : List ℕ} {x y u v : ℤ}

theorem linked_admits (H : Pool8 h Q) (hm : m ∈ tuples n Q) (hi : I ⊆ m.toFinset)
    (hu : u = 2*twist m*x) (hs : u+v = 2*twist m*y)
    (hx : Linked I x) (hy : Linked I y) (r : ℕ) [f : Fact r.Prime] :
    Admits (modulus I) u v r := by
  have g := (H.in_tuple hm).restrict hi
  by_cases h2 : r = 2
  · subst r
    left
    rw [Int.cast_natCast]
    have hq := eight_prod (fun q hq => H.eight q (from_tuple hm (hi hq)))
    exact Units.isSquare_coe_iff.mpr (FourSelmer.Local.target_square hq
      (u:=Units.mk0 (modulus I:ℚ_[2]) (Nat.cast_ne_zero.mpr g.sqfree.ne_zero)) rfl)
  by_cases ht : r ∈ m.toFinset
  · by_cases hr : r ∈ I
    · right; left
      constructor
      · rw [hu]
        push_cast
        exact scaled_square H hm hi hr hx
      · rw [←Int.cast_add,hs]
        push_cast
        exact scaled_square H hm hi hr hy
    left
    rw [Int.cast_natCast]
    exact target_square_other H hm ht hi hr
  by_cases h1 : (x : ZMod r) = 0
  · left
    rw [Int.cast_natCast]
    exact hx.at_other _ h2 h1
  by_cases h3 : (y : ZMod r) = 0
  · left
    rw [Int.cast_natCast]
    exact hy.at_other _ h2 h3
  have ht' : (twist m:ZMod r) ≠ 0 := fun e => ht
    (factor_mem (H.in_tuple hm) f.out ((CharP.cast_eq_zero_iff _ r _).mp e))
  have hd := mul_ne_zero (two_unit h2) ht'
  right; right
  refine ⟨h2,?_,?_,?_⟩
  · rw [Int.cast_natCast]
    exact fun e => ht (hi (factor_mem g f.out ((CharP.cast_eq_zero_iff _ r _).mp e)))
  · rw [hu]
    push_cast
    exact mul_ne_zero hd h1
  · rw [←Int.cast_add,hs]
    push_cast
    exact mul_ne_zero hd h3

#print axioms linked_admits
end FourSelmer.Family.Residue
