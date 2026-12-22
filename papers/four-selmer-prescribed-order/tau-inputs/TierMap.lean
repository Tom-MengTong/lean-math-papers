import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent

open TauCeti TauCeti.ContCohomology
noncomputable section
namespace FourSelmer.Tier
variable {K : Type*} [Field K] (W : WeierstrassCurve K)

def incl : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] W.TorsionCoeff 4 where
  toFun t := ⟨t.val, by
    rw [AddSubgroup.torsionBy.nsmul_iff, show (4:ℕ) = 2*2 by decide, mul_smul,
      AddSubgroup.torsionBy.nsmul_iff.mp t.property, smul_zero]⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def proj : W.TorsionCoeff 4 →+[AbsoluteGaloisGroup K] W.TorsionCoeff 2 where
  toFun t := ⟨2 • t.val, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← mul_smul]
    exact AddSubgroup.torsionBy.nsmul_iff.mp t.property⟩
  map_smul' σ x := Subtype.ext (smul_comm (2:ℕ) σ x.val)
  map_zero' := Subtype.ext (smul_zero (2:ℕ) : (2:ℕ) • (0 : W.PointCoeff) = 0)
  map_add' x y := Subtype.ext (smul_add (2:ℕ) x.val y.val)

abbrev up := explicitCoeff1 _ _ (incl W) continuous_of_discreteTopology
abbrev down := explicitCoeff1 _ _ (proj W) continuous_of_discreteTopology
abbrev forget (m : ℕ) := explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology

theorem up_down (x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 4)) :
    up W (down W x) = 2 • x := by
  unfold up down
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  exact explicitCoeff1_eq_nsmul _ _ _ _ (fun _ => rfl) x

theorem down_up (x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)) :
    down W (up W x) = 0 :=
  explicitCoeff1_explicitCoeff1_eq_zero _ _ (incl W) (proj W) _ _
    (fun t => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp t.property)) x

theorem forget_up (x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)) :
    forget W 4 (up W x) = forget W 2 x := by
  unfold up forget
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  rfl

end FourSelmer.Tier
