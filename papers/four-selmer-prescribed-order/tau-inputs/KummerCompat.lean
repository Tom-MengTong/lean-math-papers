import TierMap
import RowFinite

open TauCeti TauCeti.ContCohomology
noncomputable section
namespace FourSelmer.Tier
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))

theorem down_kummer (P : W.toAffine.Point) :
    down W (W.kummerMap 4 h₄ P) = W.kummerMap 2 h₂ P := by
  obtain ⟨Q,hQ⟩ := (W.kummerShortExact 4 h₄).proj_surjective (W.basePointCoeff P)
  change (4:ℕ) • Q = W.basePointCoeff P at hQ
  have hT : (2:ℕ) • ((2:ℕ) • Q) = W.basePointCoeff P := by rw [← mul_smul]; exact hQ
  rw [WeierstrassCurve.kummerMap_eq_H1pi h₄ hQ,WeierstrassCurve.kummerMap_eq_H1pi h₂ hT]
  unfold down
  refine (explicitCoeff1_mk _ _ (proj W) continuous_of_discreteTopology
    ⟨WeierstrassCurve.kummerCocycle hQ, WeierstrassCurve.kummerCocycle_mem_Z1 hQ⟩).trans ?_
  apply congrArg (H1pi (AbsoluteGaloisGroup K) (W.TorsionCoeff 2))
  apply Subtype.ext
  funext σ
  apply Subtype.ext
  change (2:ℕ) • (σ • Q - Q) = σ • ((2:ℕ) • Q) - (2:ℕ) • Q
  rw [smul_sub,smul_comm (2:ℕ) σ]

def rows (L : AddSubgroup (H1 (AbsoluteGaloisGroup K) W.PointCoeff)) :
    GroupType.Rows W.toAffine.Point (L.comap (forget W 2)) (L.comap (forget W 4))
      (H1 (AbsoluteGaloisGroup K) W.PointCoeff) :=
  GroupType.rowsOver L (W.kummerMap 2 h₂) (W.kummerMap 4 h₄)
    (forget W 2) (forget W 4) (up W) (down W)
    (fun _ => WeierstrassCurve.kummerMap_eq_zero_iff h₂)
    (fun _ => WeierstrassCurve.kummerMap_eq_zero_iff h₄)
    (W.range_kummerMap 2 h₂) (W.range_kummerMap 4 h₄)
    (W.range_explicitCoeff1_torsionCoeffIncl 2 h₂) (forget_up W)
    (up_down W) (down_up W) (down_kummer W h₂ h₄)

end FourSelmer.Tier
