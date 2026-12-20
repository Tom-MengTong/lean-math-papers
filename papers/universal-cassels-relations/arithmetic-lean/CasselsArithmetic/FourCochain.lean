module

public import CasselsArithmetic.WeilPush

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace MS
variable {K : Type} [Field K] [CharZero K] {W V : WeierstrassCurve K}
  [W.IsElliptic] [V.IsElliptic] (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2)
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => Isogeny.Hom.KerCoeff (ofIsogeny ψ)
local notation "R" => Isogeny.Hom.KerCoeff (ofIsogeny ψ.dual)
local notation "π₁" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ.dual)
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)

/-- Cochains in E[4] are written in the ambient geometric point group.
The last field says exactly why the global correction can be chosen zero. -/
structure ZeroCorrection (V : WeierstrassCurve K) [V.IsElliptic]
    (x y f : G → V.PointCoeff) : Prop where
  cont : Continuous f
  four : ∀ g, (4:ℕ) • f g = 0
  lift : ∀ g, (2:ℕ) • f g = x g
  cup : ∀ g h k : G, ∃ a b,
    e₂ (g • f h - f (g*h) + f g) ((g*h) • y k) a b = 0

/-- Local Kummer condition, projection on the nose, and the local
two-cocycle of Definition 3.2 written with the ordinary Weil pairing. -/
structure LocalFour (V : WeierstrassCurve K) [V.IsElliptic]
    (x y f : G → V.PointCoeff) (P : V.PointCoeff) (γ : Z2 G (UnitsCoeff K)) : Prop where
  four : ∀ g : G, (4:ℕ) • (g • P - P) = 0
  lift : ∀ g : G, (2:ℕ) • (g • P - P) = x g
  cup : ∀ g h : G, ∃ a b,
    γ.val (g,h) = e₂ (f g - (g • P - P)) (g • y h) a b

theorem raise_cochain (z : Z1 G (W.TorsionCoeff ψ.degree)) :
    ∃ f : G → V.PointCoeff, Continuous f ∧ ∀ g, π₁ (f g) = (z.val g).val := by
  let l := Function.surjInv ψ.dual.pointCoeffMap_ofIsogeny_surjective
  have e := Function.surjInv_eq ψ.dual.pointCoeffMap_ofIsogeny_surjective
  exact ⟨fun g => l (z.val g).val,
    (continuous_of_discreteTopology (f:=fun t : W.TorsionCoeff ψ.degree => l t.val)).comp
      (mem_Z1_iff.mp z.property).1,fun g => e _⟩

include d in
theorem zero_correction (z : Z1 G (W.TorsionCoeff ψ.degree)) (y : Z1 G R)
    (f : G → V.PointCoeff) (c : Continuous f) (e : ∀ g, π₁ (f g) = (z.val g).val) :
    ZeroCorrection V (fun g => π₂ (z.val g).val) (fun g => (y.val g).val) f := by
  have l (g : G) : (2:ℕ) • f g = π₂ (z.val g).val := by rw [← comp ψ d,e]
  refine ⟨c,fun g => ?_,l,fun g h k => ?_⟩
  · rw [show (4:ℕ) = 2*2 from rfl,mul_smul,l]
    rw [← ψ.coe_torsionCoeffToDualKerCoeff]
    exact right_two ψ d (ψ.torsionCoeffToDualKerCoeff (z.val g))
  let P := g • f h - f (g*h) + f g
  have p : π₁ P = 0 := by
    dsimp only [P]
    rw [map_add,map_sub,map_smul,e,e,e,(mem_Z1_iff.mp z.property).2,
      AddSubgroup.coe_add,coe_smul_torsionCoeff]
    abel
  have r : (2:ℕ) • P = 0 := by rw [← comp ψ d,p,map_zero]
  let Q := (g*h) • y.val k
  have b := right_two ψ d Q
  rw [show Q = (g*h) • y.val k from rfl,Isogeny.Hom.coe_smul_kerCoeff] at b
  refine ⟨r,b,?_⟩
  have m := push ψ d (by rw [d];exact two_unit K) P 0 Q p r
  rw [map_zero,AddMonoidHom.zero_apply,map_zero] at m
  simpa only [Q,Isogeny.Hom.coe_smul_kerCoeff] using m

end MS

end
end CasselsRelations.Arith
