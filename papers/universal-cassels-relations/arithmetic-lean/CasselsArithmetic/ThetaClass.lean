module

public import CasselsArithmetic.ThetaPolar

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
variable {K : Type} [Field K] {W : WeierstrassCurve K} [W.IsElliptic]
  {m : ℕ} {u : IsUnit (m : K)}
local notation "G" => AbsoluteGaloisGroup K
local notation "M" => W.TorsionCoeff m
local notation "U" => UnitsCoeff K

namespace ThetaWeight
variable (A : ThetaWeight W m)

def q (x : H1 G M) := A.obstruction (Quotient.out x)

theorem zero_point_class (a : Z1 G M)
    (e : explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology
      (H1pi G M a) = 0) : A.obstruction a = 0 := by
  rw [QuotientAddGroup.mk'_apply,explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff] at e
  obtain ⟨P,hP⟩ := e
  apply A.point_zero a P
  intro g
  have r := hP g
  erw [cocyclesMap1_apply] at r
  change g • P - P = W.torsionCoeffIncl m (a.val g) at r
  rw [torsionCoeffIncl_apply] at r
  exact r.symm

theorem q_mk (e : A.Weil u) (a : Z1 G M) : A.q (H1pi G M a) = A.obstruction a := by
  let b := Quotient.out (H1pi G M a)
  have eq : H1pi G M b = H1pi G M a := Quotient.out_eq _
  have z : H1pi G M (b-a) = 0 := by rw [map_sub,eq,sub_self]
  have h := A.polar e a (b-a)
  rw [add_sub_cancel,A.zero_point_class (b-a) (by rw [z,map_zero]),add_zero] at h
  have k : ((b-a : Z1 G M) : H1 G M) = 0 := z
  rw [k,map_zero,AddMonoidHom.zero_apply,add_zero] at h
  exact h

theorem q_add (e : A.Weil u) (x y : H1 G M) :
    A.q (x+y) = A.q x + A.q y + W.torsionWeilBrauerPairing m u x y := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  change A.q (H1pi G M a + H1pi G M b) = A.q (H1pi G M a) + A.q (H1pi G M b) + W.torsionWeilBrauerPairing m u (H1pi G M a) (H1pi G M b)
  rw [show H1pi G M a + H1pi G M b = H1pi G M (a+b) from rfl,A.q_mk e (a+b),A.q_mk e,A.q_mk e,symmetric_weil]
  exact A.polar e a b

theorem q_kummer [DecidableEq K] (e : A.Weil u) (x : H1 G M)
    (h : x ∈ (W.kummerMap m u).range) : A.q x = 0 := by
  rw [WeierstrassCurve.range_kummerMap,AddMonoidHom.mem_ker] at h
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [A.q_mk e]
  exact A.zero_point_class a h

end ThetaWeight

end
end CasselsRelations.Arith
