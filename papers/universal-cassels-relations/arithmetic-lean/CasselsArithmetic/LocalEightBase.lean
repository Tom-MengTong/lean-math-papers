module

public import CasselsArithmetic.FixedTwistBlocks

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LocalEight
open Delta
variable {K : Type} [Field K] [CharZero K] {X Y Z : WeierstrassCurve ℚ}
    [X.IsElliptic] [Y.IsElliptic] [Z.IsElliptic] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

def atEight (X : WeierstrassCurve ℚ) [X.IsElliptic] :
    X.TorsionCoeff 8 ≃+ (X⁄K).TorsionCoeff 8 := by
  have h : IsUnit ((8:ℕ) : K) := by norm_num
  have r : IsUnit ((8:ℕ) : ℚ) := by norm_num
  let _ : Finite (X.TorsionCoeff 8) := Nat.finite_of_card_ne_zero (by
    rw [X.natCard_torsionCoeff r]; decide)
  let _ : Finite ((X⁄K).TorsionCoeff 8) := Nat.finite_of_card_ne_zero (by
    rw [(X⁄K).natCard_torsionCoeff h]; decide)
  refine AddEquiv.ofBijective (X.torsionCoeffBaseChange τ 8)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_,by
      rw [X.natCard_torsionCoeff r,(X⁄K).natCard_torsionCoeff h]⟩)
  intro x y e
  rw [← sub_eq_zero] at e ⊢
  rw [← map_sub] at e
  apply Subtype.ext
  apply (base_zero (W := X) τ _).mp
  rw [← X.coe_torsionCoeffBaseChange τ 8 (x-y),e,ZeroMemClass.coe_zero]


omit [X.IsElliptic] in
theorem inc_base (x : X.TorsionCoeff 4) :
    inc _ (X.torsionCoeffBaseChange τ 4 x) = X.torsionCoeffBaseChange τ 8 (inc X x) := by
  apply Subtype.ext
  change (X.torsionCoeffBaseChange τ 4 x).val = _
  exact (X.coe_torsionCoeffBaseChange τ 4 x).trans (X.coe_torsionCoeffBaseChange τ 8 (inc X x)).symm

variable {m : Mark X Y} {n : Mark X Z} (M : Eight m) (N : Eight n)
def localized : Eight (localize τ m) where
  A := (atEight τ X).symm.trans (M.A.trans (atEight τ Y))
  base x := by
    obtain ⟨z,rfl⟩ := (atFour τ X).surjective x
    change atEight τ Y (M.A ((atEight τ X).symm
      (inc _ (X.torsionCoeffBaseChange τ 4 z)))) =
      inc _ ((localize τ m).f (X.torsionCoeffBaseChange τ 4 z))
    rw [inc_base,local_four,inc_base]
    change atEight τ Y (M.A ((atEight τ X).symm (atEight τ X (inc X z)))) = _
    rw [AddEquiv.symm_apply_apply,M.base]
    rfl

theorem action (σ : AbsoluteGaloisGroup K) (x : X.TorsionCoeff 8) :
    (localized τ M).action σ (X.torsionCoeffBaseChange τ 8 x) =
      X.torsionCoeffBaseChange τ 8 (M.action (absoluteGaloisGroupMap τ σ) x) := by
  change atEight τ X (M.A.symm ((atEight τ Y).symm (σ •
    atEight τ Y (M.A ((atEight τ X).symm (atEight τ X x)))))) = _
  have e (y : Y.TorsionCoeff 8) :
      σ • atEight τ Y y = atEight τ Y (absoluteGaloisGroupMap τ σ • y) :=
    (Y.torsionCoeffBaseChange_smul τ 8 σ y).symm
  rw [AddEquiv.symm_apply_apply,e,AddEquiv.symm_apply_apply]
  rfl

theorem defect_base (σ : AbsoluteGaloisGroup K) (x : X.TorsionCoeff 2) :
    defect (localized τ M) (localized τ N) σ (X.torsionCoeffBaseChange τ 2 x) =
      X.torsionCoeffBaseChange τ 2 (defect M N (absoluteGaloisGroupMap τ σ) x) := by
  obtain ⟨z,h⟩ := quarter x
  have t : (4:ℕ) • X.torsionCoeffBaseChange τ 8 z =
      inc _ (up _ (X.torsionCoeffBaseChange τ 2 x)) := by
    rw [← map_nsmul,h,up_base,inc_base]
  apply inj _
  apply inc_inj
  rw [defect_at _ _ _ _ t,up_base,inc_base,defect_at _ _ _ _ h,
    gap,gap,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,action,action,map_sub]

end LocalEight
end
end CasselsRelations.Arith
