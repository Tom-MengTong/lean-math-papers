module

public import CasselsArithmetic.FourLine

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace MS
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "R" => Isogeny.Hom.KerCoeff (ofIsogeny ψ.dual)
local notation "π₁" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ.dual)
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)


variable (x y : ψ.dual.selmerGroup (L := Loc) τ)
    (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

set_option maxHeartbeats 1400000 in
/-- Converse for every zero-correction lift and all admissible local
four-Kummer choices, with both input cocycles in the dual kernel. -/
theorem line_iff (t : AddCircle (1:ℚ)) :
    LineValue ψ τ x.val y.val t ↔
      ZMod.toRatAddCircle 2 (fullTate ψ τ d (right_of_real ψ τ d s) x y) = t := by
  refine ⟨?_,fun e => e ▸ line_exists ψ τ d x y s⟩
  rintro ⟨a,b,f,ha,hb,l,C,r,w⟩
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
    exact (cup_total ψ τ d u y s (x:=x) hz hu).sum.symm.trans w.sum
  push Not at n
  have z : (fun g => (b.val g).val) = fun _ => 0 := funext n
  rw [z] at r
  have eb : b = 0 := by
    apply Subtype.ext
    funext g
    exact Subtype.ext (n g)
  have h : y = 0 := Subtype.ext (hb.symm.trans (by rw [eb,map_zero];rfl))
  rw [h,map_zero,map_zero,empty_cup τ _ _ C r t w]

include s in
theorem compare_formulas (t : AddCircle (1:ℚ)) :
    LineValue ψ τ x.val y.val t ↔ IsoValue ψ τ d x.val y.val t :=
  (line_iff ψ τ d x y s t).trans (iso_iff ψ τ d x y s t).symm

end MS

end
end CasselsRelations.Arith
