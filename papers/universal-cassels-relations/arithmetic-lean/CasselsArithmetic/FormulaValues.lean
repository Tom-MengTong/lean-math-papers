module

public import CasselsArithmetic.DeltaZero
public import CasselsArithmetic.FourLiftPoint

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Formula
open Delta FourLift
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
  {x y : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup K
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "U" => UnitsCoeff K
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

def ambient (f : Lift x) (g : G) : X.PointCoeff := (f.a.val g).val

theorem zero (f : Lift x) (y : Z) :
    MS.ZeroCorrection X (forget x) (forget y) (ambient f) := by
  refine ⟨(continuous_of_discreteTopology (f:=fun t : M => t.val)).comp
    (mem_Z1_iff.mp f.a.property).1,
    fun g => AddSubgroup.torsionBy.nsmul_iff.mp (f.a.val g).property,fun g => ?_,
    fun g h k => ?_⟩
  · change (2:ℕ) • (f.a.val g).val = _
    rw [← AddSubgroup.coe_nsmul,f.twice]
    rfl
  have t : g • ambient f h - ambient f (g*h) + ambient f g = 0 := by
    unfold ambient
    rw [(mem_Z1_iff.mp f.a.property).2,AddSubgroup.coe_add,coe_smul_torsionCoeff]
    abel
  rw [t]
  have b : (2:ℕ) • ((g*h) • forget y k) = 0 := by
    rw [smul_comm (2:ℕ),show (2:ℕ) • forget y k = 0 from
      AddSubgroup.torsionBy.nsmul_iff.mp (y.val k).property,smul_zero]
  refine ⟨smul_zero _,b,?_⟩
  change weil (0 : V) ((g*h) • y.val k) = 0
  rw [weil,map_zero,AddMonoidHom.zero_apply,map_zero]

theorem at_point (f p : Lift x) (y : Z) (h : p.onCurve (FourLift.identity X)) :
    ∃ P γ, MS.LocalFour X (forget x) (forget y) (ambient f) P γ ∧
      unitsRepH2Equiv K (H2pi _ _ γ) = term y p f := by
  obtain ⟨P,hp⟩ := h
  change ∀ g, (p.a.val g).val = g • P - P at hp
  obtain ⟨γ,e,k⟩ := cup (diff p f) y
  refine ⟨P,γ,⟨fun g => ?_,fun g => ?_,fun g h => ?_⟩,e⟩
  · rw [← hp]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (p.a.val g).property
  · rw [← hp,← AddSubgroup.coe_nsmul,p.twice]
    rfl
  · rw [← hp]
    have a : (2:ℕ) • (ambient f g - (p.a.val g).val) = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp ((diff p f).val g).property
    have b : (2:ℕ) • (g • forget y h) = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp (g • y.val h).property
    exact ⟨a,b,k g h⟩

end Formula
end
end CasselsRelations.Arith
