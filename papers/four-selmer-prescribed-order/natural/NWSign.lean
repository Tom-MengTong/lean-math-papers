import NWChange

open TauCeti WeierstrassCurve
open scoped Classical
noncomputable section
namespace FourSelmer.Twist
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
  {d : K} {u : (SeparableClosure K)ˣ}
local notation "L" => SeparableClosure K

lemma unit_root (hd : d ≠ 0) : ∃ u : Lˣ, (u:L)^2 = algebraMap K L d := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L d) (show 0<(2:ℕ) by decide)
  have p : x ≠ 0 := by
    rintro rfl
    exact ((map_ne_zero (algebraMap K L)).mpr hd) (by rw [←h]; simp)
  exact ⟨Units.mk0 x p,h⟩

theorem conjugate (hu : (u:L)^2 = algebraMap K L d) (σ : AbsoluteGaloisGroup K)
    (P : W.PointCoeff) :
    σ • lift W hu P =
      if σ (u:L) = u then lift W hu (σ • P) else -lift W hu (σ • P) := by
  have t : σ (u:L) = u ∨ σ (u:L) = -(u:L) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←map_pow,hu,σ.commutes]
  obtain ⟨P,rfl⟩ := W.pointCoeffEquiv.surjective P
  simp only [lift,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,smul_pointCoeffEquiv]
  cases P with
  | zero =>
    simp only [← Affine.Point.zero_def,map_zero,neg_zero,ite_self]
  | some x y h =>
    rw [Affine.Point.map_some _ h]
    obtain ⟨h₁,e₁⟩ := geom_some W hu h
    obtain ⟨h₂,e₂⟩ := geom_some W hu (x := σ.toAlgHom x) (y := σ.toAlgHom y)
      ((W.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr h)
    rw [e₁,e₂,Affine.Point.map_some]
    by_cases f : σ (u:L) = u
    · rw [ite_eq_left f]
      apply (model W d).pointCoeffEquiv.congr_arg
      rw [Affine.Point.some.injEq]
      simp only [map_add,map_mul,map_div₀,map_ofNat,map_pow,map_zero,AlgEquiv.coe_toAlgHom,
        AlgEquiv.commutes,f,and_self]
    · rw [ite_eq_right f,←map_neg,Affine.Point.neg_some]
      apply (model W d).pointCoeffEquiv.congr_arg
      rw [Affine.Point.some.injEq]
      simp only [map_add,map_mul,map_div₀,map_ofNat,map_pow,map_zero,AlgEquiv.coe_toAlgHom,
        AlgEquiv.commutes,t.resolve_left f,Affine.negY]
      have e : ((model W d).baseChange L).toAffine.a₁ = 0 := map_zero (algebraMap K L)
      have a : ((model W d).baseChange L).toAffine.a₃ = 0 := map_zero (algebraMap K L)
      rw [e,a]
      constructor <;> ring

#print axioms conjugate
end FourSelmer.Twist
