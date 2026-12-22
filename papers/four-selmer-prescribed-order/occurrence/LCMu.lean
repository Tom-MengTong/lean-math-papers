import LCFour
import LCField
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SelmerGroup

/-! Over finite fields of odd characteristic the split curve realizes
every unit triple of square norm. This uses the kernel of x minus T
and finite group cardinalities, with no point-count estimate. -/
open Polynomial WeierstrassCurve.Affine FourSelmer.Place.Cover
open scoped Classical
noncomputable section
namespace FourSelmer.Family.Residue
variable {K : Type*} [Field K] [Fintype K] {d P M : K}

lemma finite_points (W : WeierstrassCurve.Affine K) : Finite W.Point := by
  let f : W.Point → Option (K × K)
    | .zero => none
    | .some x y _ => some (x,y)
  apply Finite.of_injective f
  intro x y e
  cases x <;> cases y <;> simp [f] at e ⊢
  exact e

omit [Fintype K] in
lemma four [w : (curve d P M).IsElliptic] (e : Separated (curve d P M).toAffine
    (2*d*P) (2*d*M)) [Finite (curve d P M).toAffine.Point] :
    4 ≤ Nat.card (nsmulAddMonoidHom (α := (curve d P M).toAffine.Point) 2).ker := by
  let W := (curve d P M).toAffine
  have h (x : K) (hx : x = 0 ∨ x = -(2*d*P) ∨ x = 2*d*M) : W.Nonsingular x 0 := by
    rw [← W.equation_iff_nonsingular,W.equation_iff,cubic]
    rcases hx with rfl|rfl|rfl <;> ring
  have a := h 0 (.inl rfl)
  have b := h (-(2*d*P)) (.inr (.inl rfl))
  have c := h (2*d*M) (.inr (.inr rfl))
  let S : Set W.Point := {0,Point.some _ _ a,Point.some _ _ b,Point.some _ _ c}
  have h₃ : -(2*d*P) ≠ 2*d*M := fun u => e.both (by linear_combination -u)
  have hc : S.ncard = 4 := by
    refine Set.ncard_eq_four.mpr ⟨0,Point.some _ _ a,Point.some _ _ b,Point.some _ _ c,
      ?_,?_,?_,?_,?_,?_,rfl⟩
    · intro z; cases z
    · intro z; cases z
    · intro z; cases z
    · have hn : (0:K) ≠ -(2*d*P) := fun u => e.first (neg_eq_zero.mp u.symm)
      simp [hn]
    · simp [Ne.symm e.second]
    · simp [h₃]
  have hz {x : K} (hh : W.Nonsingular x 0) : (2:ℕ) • Point.some x 0 hh = 0 := by
    rw [two_smul,Point.add_self_of_Y_eq (by simp [negY,W,curve])]
  let T := (nsmulAddMonoidHom (α:=W.Point) 2).ker
  have sub : S ⊆ T := by
    intro x hx
    change (2:ℕ) • x = 0
    rcases hx with rfl|rfl|rfl|rfl
    · simp
    · exact hz a
    · exact hz b
    · exact hz c
  rw [←hc]
  exact (Set.ncard_le_ncard sub).trans_eq (Nat.card_coe_set_eq (T:Set W.Point)).symm

theorem all_classes (h₂ : (2:K) ≠ 0) (hd : d ≠ 0) (hp : P ≠ 0)
    (hm : M ≠ 0) (hs : P+M ≠ 0) :
    letI := smooth h₂ hd hp hm hs
    let W := (curve d P M).toAffine
    (μ (W:=W)).range = W.normM.ker := by
  intro W
  let _ : W.IsElliptic := smooth h₂ hd hp hm hs
  let _ := finite_points W
  let _ : AddGroup.FG W.Point :=
    AddGroup.fg_iff.mpr ⟨Set.univ,AddSubgroup.closure_univ,Set.finite_univ⟩
  have e := split h₂ hd hp hm hs
  obtain ⟨f,c⟩ := norm_bound e
  have h : 4 ≤ Nat.card (μ (W:=W)).range := by
    rw [card_range_μ]
    exact (four e).trans (Nat.le_mul_of_pos_left _ (by positivity))
  apply SetLike.coe_injective
  exact Set.eq_of_subset_of_ncard_le (range_μ_le_ker_normM (W:=W))
    (by rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]; exact c.trans h)
    (Set.toFinite _)

#print axioms all_classes
end FourSelmer.Family.Residue
