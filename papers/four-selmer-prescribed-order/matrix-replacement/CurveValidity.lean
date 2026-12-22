import GeometricRow

/-! Validity for *all* nonsingular arithmetic inputs, with no marking
or pairing required outside the retained sample. -/
open FourSelmer.Chart
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p d : ℕ} {l k : ℤ} {ν : Bool} {V : Places} {m : List ℕ}

theorem RowSize.valid (s : RowSize l k p d) (ν : Bool) (V : Places)
    (hfg : AddGroup.FG (model ν l k p d).toAffine.Point)
    (hfin : Finite (Tier.sel (model ν l k p d) V.fin (fun _ : Unit => V.inf) 2)) :
    (realRow V ν l k p d).valid := by
  have hE := s.nonsingular ν
  simp only [realRow,dite_eq_left hE]
  let W := model ν l k p d
  let S := Tier.localSha W V.fin (fun _ : Unit => V.inf)
  let unit2 : IsUnit ((2:ℕ) : ℚ) := by norm_num
  let unit4 : IsUnit ((4:ℕ) : ℚ) := by norm_num
  obtain ⟨r,j,hjr,hr,hj,hg⟩ := Tier.some_type W V.fin (fun _ : Unit => V.inf)
    unit2 unit4 (s.image ν) hfin
  refine ⟨r,j,hjr,hr,?_,?_,hg⟩
  · rw [Tier.sel_eq] at hr hj
    have ht : Nat.card {x : W.toAffine.Point | (2:ℕ) • x = 0} = 4 := by
      obtain ⟨hd,hP,hM⟩ := s.shifts ν
      rw [Nat.card_coe_set_eq]
      exact Family.roots_four hd hP hM (s.sum ν)
    let D := Tier.rows W unit2 unit4 S
    have hi := s.image ν D.k D.ker2
    have hx := Tier.elementary_row W unit2 unit4 S ht hi hr hj
    have : Finite (S.comap (Tier.forget W 2)) := Nat.finite_of_card_ne_zero (by rw [hr]; positivity)
    rw [GroupType.elementary_type,GroupType.finite_iff_rank_zero D.k D.ker2 ht hi] at hx
    exact hx
  · have ht : Nat.card {x : W.toAffine.Point | (2:ℕ) • x = 0} = 4 := by
      obtain ⟨hd,hP,hM⟩ := s.shifts ν
      rw [Nat.card_coe_set_eq]
      exact Family.roots_four hd hP hM (s.sum ν)
    rw [Tier.sel_eq] at hj
    have hu := Tier.rank_product W unit2 unit4 S ht hj
    intro hk he
    change Module.finrank ℤ W.toAffine.Point = 0 at hk
    change GroupType.elementary S at he
    have hv : Tier.twoOfFour S = {0} := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact he 2 y hy
      · rintro (rfl : x = 0)
        exact ⟨0,by simp,by simp⟩
    rw [hk,hv] at hu
    simpa using hu

theorem Marked.valid (f : Marked V ν l k n p m) (s : RowSize l k p (twist m))
    (hfg : AddGroup.FG (model ν l k p (twist m)).toAffine.Point) :
    (realRow V ν l k p (twist m)).valid :=
  s.valid ν V hfg (Nat.finite_of_card_ne_zero (by rw [f.mark.two_size]; positivity))

#print axioms RowSize.valid
#print axioms Marked.valid
end FourSelmer.Pick
