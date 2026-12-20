module

public import CasselsArithmetic.CommonKummer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

/- There is a unique identification of two modules of order two. -/
section
variable {A B G : Type} [AddCommGroup A] [AddCommGroup B] [Group G]
  [DistribMulAction G A] [DistribMulAction G B]
  (ha : Nat.card A = 2) (hb : Nat.card B = 2)

include ha in
theorem two_ext {x y : A} (h : x = 0 ↔ y = 0) : x = y := by
  by_cases e : x = 0
  · exact e.trans (h.mp e).symm
  exact ((Nat.card_eq_two_iff' 0).mp ha).unique e (mt h.mpr e)

include ha in
theorem twice_zero (x : A) : x+x = 0 := by
  have e : x = -x := two_ext ha (by simp)
  exact eq_neg_iff_add_eq_zero.mp e

include ha hb in
theorem identify_two :
    ∃ f : A →+[G] B, Function.Bijective f := by
  obtain ⟨z,n,_⟩ := (Nat.card_eq_two_iff' (0:B)).mp hb
  let f (x : A) : B := if x = 0 then 0 else z
  have tst (x : A) : f x = 0 ↔ x = 0 := by simp [f,n]
  let g : A →+[G] B := {
    toFun := f
    map_zero' := (tst _).mpr rfl
    map_add' := by
      intro x y
      by_cases a : x = 0
      · rw [a,zero_add,(tst _).mpr rfl,zero_add]
      by_cases b : y = 0
      · rw [b,add_zero,(tst _).mpr rfl,add_zero]
      have e := ((Nat.card_eq_two_iff' 0).mp ha).unique a b
      rw [e,twice_zero ha,twice_zero hb,(tst _).mpr rfl]
    map_smul' := by
      intro σ x
      apply two_ext hb
      change f (σ • x) = 0 ↔ σ • f x = 0
      rw [tst,smul_eq_zero_iff_eq,smul_eq_zero_iff_eq,tst] }
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hb];decide)
  refine ⟨g,(Nat.bijective_iff_injective_and_card g).mpr ⟨?_,ha.trans hb.symm⟩⟩
  intro x y e
  apply two_ext ha
  rw [← tst x,← tst y]
  exact iff_of_eq (congrArg (fun t : B => t = 0) e)
end

end
end CasselsRelations.Arith
