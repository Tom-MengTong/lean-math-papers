import NTMeet
import IndexBounds

/-! The two maximal injection ranks recover the invariants of the
unquotiented group. -/
open FourSelmer.GroupType
noncomputable section
namespace FourSelmer.Pure

variable {R A G H : Type} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H] (D : Rows R A G H) {r j : ℕ}

lemma quotient_exponent (T : AddSubgroup G) {n : ℕ} (e : ∀ x : G, n • x = 0)
    (y : G ⧸ T) : n • y = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective T y
  rw [←map_nsmul,e,map_zero]

theorem two_rank (h : elementary R) (a : ∀ x : A, (2:ℕ) • x = 0)
    (p : Nat.card {x : R | (2:ℕ) • x = 0}=4) (c : Nat.card A = 2^(r+2)) :
    Rank 2 (A ⧸ image D.k) r := by
  apply two (quotient_exponent _ a)
  rw [torsion_ker D h a]
  have v := D.i.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [torsion_card D h p,c,pow_add] at v
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) v.symm

theorem four_rank [Finite G] (h : elementary R) (a : ∀ x : A, (2:ℕ) • x = 0)
    {u : ℕ} (d : Nonempty (G ≃+ shape u j)) :
    Rank 4 (G ⧸ image D.l) j := by
  apply four (quotient_exponent _ (kill_four D a))
  rw [←Nat.card_congr (doubleEquiv (transverse D h a)).toEquiv]
  exact twice_count d.some

/-- No presentation, cardinality of the four-group, or cyclic
decomposition of the torsion image is assumed. -/
theorem identify_both [Finite A] (h : elementary R) (a : ∀ x : A, (2:ℕ) • x = 0)
    (p : Nat.card {x : R | (2:ℕ) • x = 0}=4) :
    ∃ r j : ℕ, Rank 2 (A ⧸ image D.k) r ∧ Rank 4 (G ⧸ image D.l) j ∧
      j ≤ r ∧ Nat.card A = 2^(r+2) ∧ Nat.card D.p.range = 4*2^j ∧
      Nonempty (G ≃+ shape (r+2-j) j) := by
  have m : (D.i.ker : Set A) = D.k '' {x : R | (2:ℕ) • x = 0} := by
    ext x
    exact D.torsion x
  have e : Nat.card (D.k '' {x : R | (2:ℕ) • x = 0}) = 4 := by
    rw [←m];exact torsion_card D h p
  obtain ⟨r,j,hjr,hr,hj,hg⟩ := D.indices a e
  have : Finite G := D.finite_four
  exact ⟨r,j,two_rank D h a p hr,four_rank D h a hg,hjr,hr,hj,hg⟩

structure Identified (D : Rows R A G H) (r j : ℕ) : Prop where
  small : j ≤ r
  card : Nat.card A = 2^(r+2)
  lift : Nat.card D.p.range = 4*2^j
  type : Nonempty (G ≃+ shape (r+2-j) j)

theorem from_ranks [Finite A] (h : elementary R) (a : ∀ x : A, (2:ℕ) • x = 0)
    (p : Nat.card {x : R | (2:ℕ) • x = 0}=4)
    (s : Rank 2 (A ⧸ image D.k) r) (t : Rank 4 (G ⧸ image D.l) j) :
    Identified D r j := by
  obtain ⟨_,_,x,y,u,v,w,z⟩ := identify_both D h a p
  rw [s.unique x,t.unique y]
  exact ⟨u,v,w,z⟩

#print axioms identify_both
#print axioms from_ranks
end FourSelmer.Pure
