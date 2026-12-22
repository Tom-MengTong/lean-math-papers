import NCRigid
import NCWeil

/-! Apply the centralizer calculation to E[2] and E[4] over Q. -/
open TauCeti WeierstrassCurve FourSelmer.Twist FourSelmer.Favored
noncomputable section
namespace FourSelmer.Boundary
variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (h : Good W)

abbrev D (σ : AbsoluteGaloisGroup ℚ) : W.TorsionCoeff 2 →+ W.TorsionCoeff 2 :=
  delta (points W h) σ

lemma eval_four (σ : AbsoluteGaloisGroup ℚ) (x : W.TorsionCoeff 4) :
    ∃ y : W.TorsionCoeff 2, y.val = (2:ℕ) • x.val ∧
      (D W h σ y).val = σ • x.val - x.val := by
  have e : (4:ℕ) • x.val = 0 := AddSubgroup.torsionBy.nsmul_iff.mp x.property
  have k : (2:ℕ) • x.val ∈ two W.PointCoeff := two_iff.mpr (by rw [←mul_smul];exact e)
  exact ⟨⟨_,k⟩,rfl,lift_eval (points W h) σ (x:=x.val) rfl⟩

theorem commutant (f : W.TorsionCoeff 2 →+ W.TorsionCoeff 2)
    (e : ∀ σ x, f (D W h σ x) = D W h σ (f x)) :
    f = 0 ∨ f = AddMonoidHom.id _ := by
  obtain ⟨τ,t,r⟩ := RealPlace.invert
  have c := RealPlace.nonscalar W h r
  apply rigid (points W h) ((noLine_iff W).mpr h.cyclic) (τ:=τ) _ _ _ f e
  · intro x
    change τ • τ • x = x
    rw [←mul_smul,t,one_smul]
  · intro z
    apply c
    left
    intro x
    obtain ⟨y,_,v⟩ := eval_four W h τ x
    rw [show D W h τ = 0 from z,AddMonoidHom.zero_apply,AddSubgroup.coe_zero] at v
    apply Subtype.ext
    rw [coe_smul_torsionCoeff]
    exact sub_eq_zero.mp v.symm
  intro z
  apply c
  right
  intro x
  obtain ⟨y,d,v⟩ := eval_four W h τ x
  rw [show D W h τ = AddMonoidHom.id _ from z,AddMonoidHom.id_apply] at v
  apply Subtype.ext
  rw [coe_smul_torsionCoeff,AddSubgroup.coe_neg]
  apply sub_left_injective (b:=x.val)
  change τ • x.val - x.val = -x.val - x.val
  rw [←v,sub_eq_add_neg,←neg_add,←two_nsmul,←d]
  have k := two_iff.mp y.property
  rw [two_nsmul] at k
  exact (neg_eq_of_add_eq_zero_left k).symm

theorem no_extra (f : W.TorsionCoeff 2 ≃+ W.TorsionCoeff 2)
    (e : ∀ σ x, f (D W h σ x) = D W h σ (f x)) : ∀ x, f x = x := by
  rcases commutant W h f.toAddMonoidHom e with q|q
  · intro x
    have p (y : W.TorsionCoeff 2) : f y = 0 := DFunLike.congr_fun q y
    exact f.injective ((p _).trans (p _).symm)
  exact fun x => DFunLike.congr_fun q x

#print axioms commutant
#print axioms no_extra
end FourSelmer.Boundary
