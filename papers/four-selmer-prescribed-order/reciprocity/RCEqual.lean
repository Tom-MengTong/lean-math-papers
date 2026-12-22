import RCGlobal

/-! When both branches are missing, the two targets have the
same local squareclass. At a common ramified place pairwise
quadratic residuosity is essential. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace FourSelmer.Family.Residue
open scoped Classical
noncomputable section
namespace FourSelmer.Place.Recip
variable {h n p A B : ℕ} {Q I J : Finset ℕ} {m : List ℕ}

lemma allowed (H : Pool8 h Q) (hm : m ∈ tuples n Q) (hi : I ⊆ m.toFinset) :
    Allowed I := fun q hq => ⟨(H.in_tuple hm _ (hi hq)).1,H.eight q (from_tuple hm (hi hq))⟩

lemma nonsplit_unit [f : Fact p.Prime] (hp : p ≠ 2) (ha : ¬ SplitAt A p)
    (hb : ¬ SplitAt B p) (na : ¬p ∣ A) (nb : ¬p ∣ B) :
    IsSquare ((A:ℚ_[p])*B) := by
  have a := mt (CharP.cast_eq_zero_iff (ZMod p) p A).mp na
  have b := mt (CharP.cast_eq_zero_iff (ZMod p) p B).mp nb
  have e : quadraticChar (ZMod p) A = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (fun s => ha ⟨f.out,hp,a,s⟩)
  have g : quadraticChar (ZMod p) B = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (fun s => hb ⟨f.out,hp,b,s⟩)
  have sq : IsSquare ((A:ZMod p)*B) :=
    (quadraticChar_one_iff_isSquare (mul_ne_zero a b)).mp (by rw [map_mul,e,g]; norm_num)
  rw [←Nat.cast_mul,←PadicInt.coe_natCast]
  apply local_square hp
  · rw [map_natCast,Nat.cast_mul]; exact mul_ne_zero a b
  · rwa [map_natCast,Nat.cast_mul]

theorem nonsplit [f : Fact p.Prime] (hp : p ≠ 2) (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hi : I ⊆ m.toFinset) (hj : J ⊆ m.toFinset)
    (ha : ¬ SplitAt (modulus I) p) (hb : ¬ SplitAt (modulus J) p) :
    IsSquare ((modulus I:ℚ_[p])*modulus J) := by
  by_cases hI : p ∣ modulus I
  · have hJ := ((pool_target H hm hj hi).splits p f.out hI).resolve_right hb
    have ei := factor_mem ((H.in_tuple hm).restrict hi) f.out hI
    have ej := factor_mem ((H.in_tuple hm).restrict hj) f.out hJ
    have a := target_square_remove H hm (hi ei) hi ei
    have b := target_square_remove H hm (hj ej) hj ej
    have eq : (modulus I:ℚ_[p])*modulus J =
        (p:ℚ_[p])*p*((↑(modulus I / p:ℕ):ℚ_[p])*↑(modulus J / p:ℕ)) := by
      rw [mul_mul_mul_comm,←Nat.cast_mul p (modulus I / p),←Nat.cast_mul p (modulus J / p),
        Nat.mul_div_cancel' hI,
        Nat.mul_div_cancel' hJ]
    rw [eq]
    exact IsSquare.mul ⟨_,rfl⟩ (a.mul b)
  have hJ : ¬p ∣ modulus J := fun hd => ha
    (((pool_target H hm hi hj).splits p f.out hd).resolve_left hI)
  exact nonsplit_unit hp ha hb hI hJ

theorem cancel (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hi : I ⊆ m.toFinset) (hj : J ⊆ m.toFinset) {x : ℚ} (hx : x ≠ 0)
    (ha : ¬ SplitAt (modulus I) p) (hb : ¬ SplitAt (modulus J) p) :
    factor x (modulus J) p * factor x (modulus I) p = 1 := by
  by_cases hp : p.Prime
  · by_cases ht : p = 2
    · subst p
      rw [two hx (pool_target H hm hi hj).eight,two hx (pool_target H hm hj hi).eight,one_mul]
    let : Fact p.Prime := ⟨hp⟩
    rw [prime,prime,←H_mul_right]
    exact H_square_right (by exact_mod_cast hx)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (allowed H hm hj).nz)
        (Nat.cast_ne_zero.mpr (allowed H hm hi).nz)) (nonsplit ht H hm hj hi hb ha)
  rw [other hp,other hp,one_mul]

#print axioms cancel
end FourSelmer.Place.Recip
