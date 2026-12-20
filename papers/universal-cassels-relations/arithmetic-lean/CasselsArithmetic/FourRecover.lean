module

public import CasselsArithmetic.FourLocal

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

omit [CharZero K] [W.IsElliptic] in
theorem coef_Z1 {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] (i : M →+ W.PointCoeff)
    (j : Function.Injective i) (e : ∀ (g : G) x, i (g • x) = g • i x)
    (z : G → W.PointCoeff) (c : Continuous z)
    (r : ∀ g h : G, z (g*h) = g • z h + z g)
    (l : ∀ g, z g ∈ i.range) :
    ∃ a : Z1 G M, ∀ g, i (a.val g) = z g := by
  let b := Function.invFun i
  have eq (g : G) : i (b (z g)) = z g := by
    obtain ⟨m,t⟩ := l g
    rw [← t,show b (i m) = m from Function.leftInverse_invFun j m]
  refine ⟨⟨b ∘ z,mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp c,?_⟩⟩,eq⟩
  intro g h
  apply j
  simp only [Function.comp_apply,map_add,e,eq]
  rw [r]

theorem line_of_zero (P Q : V.PointCoeff) (p : (2:ℕ) • P = 0) (q : (2:ℕ) • Q = 0)
    (b : Q ≠ 0) (k : π₁ Q = 0) (i : e₂ P Q p q = 0)
    (u : IsUnit ((2:ℕ) : K)) : π₁ P = 0 := by
  by_contra n
  let X : V.TorsionCoeff 2 := ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr p⟩
  let Y : V.TorsionCoeff 2 := ⟨Q,AddSubgroup.torsionBy.nsmul_iff.mpr q⟩
  have nx : X ≠ 0 := fun e => n (by rw [show P = 0 from congrArg Subtype.val e,map_zero])
  have ny : Y ≠ 0 := fun e => b (congrArg Subtype.val e)
  have ne : X ≠ Y := fun e => n (by rw [show P = Q from congrArg Subtype.val e,k])
  change kummerCoeffInclHom K 2 (V.torsionCoeffWeilPairing 2 _ X Y) = 0 at i
  rw [torsionCoeffWeilPairing_two_eq_mu2NegOne _ nx ny ne,kummerCoeffInclHom_apply,
    map_eq_zero_iff _ (kummerCoeffIncl_injective K 2)] at i
  let _ := u.invertible
  exact mu2NegOne_ne_zero i

include d in
theorem recover_z (x y : Z1 G R) (f : G → V.PointCoeff)
    (h : ZeroCorrection V (fun g => (x.val g).val) (fun g => (y.val g).val) f)
    (n : ∃ k, (y.val k).val ≠ 0) :
    ∃ z : Z1 G (W.TorsionCoeff ψ.degree), (∀ g, π₁ (f g) = (z.val g).val) ∧
      ∀ g, ψ.torsionCoeffToDualKerCoeff (z.val g) = x.val g := by
  obtain ⟨k,b⟩ := n
  have r (g t : G) : π₁ (f (g*t)) = g • π₁ (f t) + π₁ (f g) := by
    obtain ⟨u,v,w⟩ := h.cup g t k
    have q := line_of_zero ψ _ _ u v (fun u => b ((smul_eq_zero_iff_eq _).mp u))
      (by rw [map_smul,show π₁ (y.val k).val = 0 from (y.val k).property,smul_zero]) w (two_unit K)
    rw [map_add,map_sub,map_smul] at q
    rw [← sub_eq_zero,show π₁ (f (g*t)) - (g • π₁ (f t) + π₁ (f g)) =
      -(g • π₁ (f t) - π₁ (f (g*t)) + π₁ (f g)) by abel,q,neg_zero]
  have l (g : G) : π₁ (f g) ∈ (W.torsionCoeffIncl ψ.degree).toAddMonoidHom.range := by
    have t : ψ.degree • π₁ (f g) = 0 := by
      rw [← map_nsmul,d,h.lift];exact (x.val g).property
    exact ⟨⟨_,AddSubgroup.torsionBy.nsmul_iff.mpr t⟩,W.torsionCoeffIncl_apply _⟩
  obtain ⟨z,e⟩ := coef_Z1 (W.torsionCoeffIncl ψ.degree).toAddMonoidHom
    (fun _ _ eq => Subtype.ext (by simpa using eq)) (fun g a => by simp)
    (fun g => π₁ (f g)) (continuous_of_discreteTopology.comp h.cont) r l
  have m (g : G) : π₁ (f g) = (z.val g).val := by simpa using (e g).symm
  refine ⟨z,m,fun g => Subtype.ext ?_⟩
  rw [Isogeny.coe_torsionCoeffToDualKerCoeff,← m,comp ψ d,h.lift]

end MS

end
end CasselsRelations.Arith
