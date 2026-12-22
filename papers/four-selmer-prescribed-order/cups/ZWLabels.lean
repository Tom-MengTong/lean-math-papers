import EVGeometry

/-! All pairs of admissible labels are locally orthogonal, with no
disjointness hypothesis. In the diagonal case multiply norms -1 and -q. -/
noncomputable section
open Finset FourSelmer.NormGrid
namespace FourSelmer.Place
variable {p h n q : ℕ} {Q I J : Finset ℕ} {m : List ℕ}

theorem label_norm (P : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hi : I ⊆ m.toFinset) (hq : q ∈ m.toFinset) :
    Has q (modulus I) := by
  have he := from_tuple hm hq
  have hs : ({q} : Finset ℕ) ⊆ Q := singleton_subset_iff.mpr he
  have e : modulus {q} = q := by simp [modulus]
  have g := (P.in_tuple hm).restrict hi
  refine has_all g.sqfree.ne_zero ?_
  intro r hr hd
  have ir := factor_mem g hr hd
  by_cases c : r = q
  · subst r
    have neg : Has q (-1) := e ▸ has_neg P hs (singleton_nonempty q)
    simpa only [neg_one_mul,neg_neg] using neg.mul (has_radical (P.basic q he).1.ne_zero)
  rw [←e]
  refine has_odd P hs (singleton_nonempty q) hr (hr.odd_of_ne_two ?_) ?_
  · have := P.eight _ (from_tuple hm (hi ir))
    omega
  intro r' h'
  have v := mem_singleton.mp h'
  subst r'
  exact P.together hm (List.mem_toFinset.mp (hi ir)) (List.mem_toFinset.mp hq) c

theorem labels_orthogonal [Fact p.Prime] (P : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hi : I ⊆ m.toFinset) (hj : J ⊆ m.toFinset) :
    H p (modulus I) (modulus J) = 1 := by
  have hn := ((P.in_tuple hm).restrict hi).sqfree.ne_zero
  have h : (modulus I:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  induction J using Finset.induction_on with
  | empty =>
    rw [show modulus ∅ = 1 by simp [modulus],Nat.cast_one]
    exact H_square_right h (show (1:ℚ_[p]) ≠ 0 by norm_num) ⟨1,(one_mul _).symm⟩
  | @insert r S i ih =>
    have k := hj (mem_insert_self r S)
    have nr := (P.basic _ (from_tuple hm k)).1.ne_zero
    obtain ⟨a,u⟩ := label_norm P hm hi k
    rw [show modulus (insert r S) = r * modulus S from prod_insert i,Nat.cast_mul,H_mul_right,
      ih ((subset_insert r S).trans hj),mul_one]
    apply Recip.norm_trivial h (Nat.cast_ne_zero.mpr nr) (a.x:ℚ_[p]) (a.y:ℚ_[p])
    simpa only [Point.N,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using
      congrArg (fun c : ℚ => (c:ℚ_[p])) u.symm

#print axioms labels_orthogonal
end FourSelmer.Place
