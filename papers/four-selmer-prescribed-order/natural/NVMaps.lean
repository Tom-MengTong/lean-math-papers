import NVLevel

/-! Neighbouring maps at all levels on torsion coefficients and
on cohomological Selmer groups. -/
open TauCeti TauCeti.ContCohomology
noncomputable section
namespace FourSelmer.Tower

variable {K : Type} [Field K] (W : WeierstrassCurve K) (n : ℕ)

def liftCoeff : W.TorsionCoeff n →+[AbsoluteGaloisGroup K] W.TorsionCoeff (n*2) where
  toFun t := ⟨t.val,by
    rw [AddSubgroup.torsionBy.nsmul_iff,mul_comm n 2,mul_smul,
      AddSubgroup.torsionBy.nsmul_iff.mp t.property,smul_zero]⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def lowerCoeff : W.TorsionCoeff (n*2) →+[AbsoluteGaloisGroup K] W.TorsionCoeff n where
  toFun t := ⟨2 • t.val,by
    rw [AddSubgroup.torsionBy.nsmul_iff,←mul_smul]
    exact AddSubgroup.torsionBy.nsmul_iff.mp t.property⟩
  map_smul' σ x := Subtype.ext (smul_comm (2:ℕ) σ x.val)
  map_zero' := Subtype.ext (smul_zero (2:ℕ) : (2:ℕ) • (0 : W.PointCoeff) = 0)
  map_add' x y := Subtype.ext (smul_add (2:ℕ) x.val y.val)

abbrev inc := explicitCoeff1 _ _ (liftCoeff W n) continuous_of_discreteTopology
abbrev mult := explicitCoeff1 _ _ (lowerCoeff W n) continuous_of_discreteTopology

lemma inc_mult (x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff (n*2))) :
    inc W n (mult W n x) = 2 • x := by
  unfold inc mult
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  exact explicitCoeff1_eq_nsmul _ _ _ _ (fun _ => rfl) x

lemma forget_inc (x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff n)) :
    Tier.forget W (n*2) (inc W n x) = Tier.forget W n x := by
  unfold inc Tier.forget
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  rfl

variable [NumberField K]

def up : S W n →+ S W (n*2) := ((inc W n).comp (S W n).subtype).codRestrict _ (by
  intro x
  change Tier.forget W (n*2) (inc W n x.val) ∈ W.sha
  rw [forget_inc]
  exact x.property)

def down : S W (n*2) →+ S W n := ((mult W n).comp (S W (n*2)).subtype).codRestrict _ (by
  intro x
  change Tier.forget W n (mult W n x.val) ∈ W.sha
  rw [←forget_inc,inc_mult,map_nsmul]
  exact W.sha.nsmul_mem x.property 2)

theorem comp (x : S W (n*2)) : up W n (down W n x) = 2 • x :=
  Subtype.ext (inc_mult W n x.val)

variable [DecidableEq K] [W.IsElliptic] [NeZero n]

theorem commute (x : W.toAffine.Point) :
    down W n (kummer W (n*2) x) = kummer W n x := by
  apply Subtype.ext
  change mult W n (W.kummerMap (n*2) (unit K _) x) = W.kummerMap n (unit K _) x
  obtain ⟨Q,hQ⟩ := (W.kummerShortExact (n*2) (unit K _)).proj_surjective (W.basePointCoeff x)
  change (n*2) • Q = W.basePointCoeff x at hQ
  have hT : n • ((2:ℕ) • Q) = W.basePointCoeff x := by rw [←mul_smul];exact hQ
  rw [WeierstrassCurve.kummerMap_eq_H1pi (unit K _) hQ,
    WeierstrassCurve.kummerMap_eq_H1pi (unit K _) hT]
  unfold mult
  refine (explicitCoeff1_mk _ _ (lowerCoeff W n) continuous_of_discreteTopology
    ⟨WeierstrassCurve.kummerCocycle hQ, WeierstrassCurve.kummerCocycle_mem_Z1 hQ⟩).trans ?_
  apply congrArg (H1pi (AbsoluteGaloisGroup K) (W.TorsionCoeff n))
  apply Subtype.ext
  funext σ
  apply Subtype.ext
  change (2:ℕ) • (σ • Q - Q) = σ • ((2:ℕ) • Q) - (2:ℕ) • Q
  rw [smul_sub,smul_comm (2:ℕ) σ]

#print axioms comp
#print axioms commute
end FourSelmer.Tower
