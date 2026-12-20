module

public import CasselsArithmetic.SignedIso
public import CasselsArithmetic.OrdinaryEquality

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ


open MS
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)
local notation "J" => ψ.dual.selmerGroupToTorsion (L := Loc) τ

variable (x y : ψ.dual.selmerGroup (L := Loc) τ)

set_option maxHeartbeats 1400000 in
theorem four :
    FourValue V τ (J x) (J y) (ZMod.toRatAddCircle 2 (form ψ τ d x y)) := by
  obtain ⟨w,hw,a,ha,h⟩ := normalize ψ τ d x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ w
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective _ y.val
  obtain ⟨f,c,e⟩ := raise_cochain ψ z
  exact ⟨ψ.degree_dual.trans d,_,_,f,on_left ψ τ x z hw,on_right ψ τ y b hb,
    zero_correction ψ d z b f c e,cups ψ τ d a y,four_place ψ τ d z b y hb f e a ha,
    total ψ τ d hw ha (zero_real ψ τ d h y)⟩

set_option maxHeartbeats 1600000 in
theorem recover {t : AddCircle (1:ℚ)} (l₀ : LineValue ψ τ x.val y.val t) :
    ZMod.toRatAddCircle 2 (form ψ τ d x y) = t := by
  obtain ⟨a,b,f,ha,hb,l,C,r,w⟩ := l₀
  by_cases n : ∃ k, (b.val k).val ≠ 0
  · obtain ⟨z,e,m⟩ := recover_z ψ d a b f l n
    have hz := (projected_class ψ z a m).trans ha
    have j : (fun g => (a.val g).val) = (fun g => π₂ (z.val g).val) := by
      funext g
      rw [← m,Isogeny.coe_torsionCoeffToDualKerCoeff]
    rw [j] at r
    choose u hu hi using fun v => recover_place ψ τ d z b y hb f e C v (r v)
    have i : C = cups ψ τ d u y := funext hi
    rw [i] at w
    exact (total ψ τ d (x:=x) (y:=y) hz hu w.real).sum.symm.trans w.sum
  push Not at n
  have z : (fun g => (b.val g).val) = fun _ => 0 := funext n
  rw [z] at r
  have eb : b = 0 := by
    apply Subtype.ext
    funext g
    exact Subtype.ext (n g)
  have h : y = 0 := Subtype.ext (hb.symm.trans (by rw [eb,map_zero];rfl))
  rw [h,map_zero,map_zero,empty_cup τ _ _ C r t w]

end Signed
end
end CasselsRelations.Arith
