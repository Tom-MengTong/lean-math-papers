module

public import CasselsArithmetic.OldUnitUnramified

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace OldUnit
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [pp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "C" => SeparableClosure ℚ_[p]
local notation "V" => valuation (SeparableClosure ℚ_[p])
local notation "ι" => algebraMap ℚ_[p] (SeparableClosure ℚ_[p])
local notation "G" => AbsoluteGaloisGroup ℚ_[p]
variable {X : WeierstrassCurve ℚ_[p]}
open Mixed Delta
open ResiduePair
variable [X.IsElliptic] {T : X.TorsionCoeff 2} {s t : AbsoluteGaloisGroup ℚ_[p]} {d : ℚ_[p]}
local notation "M" => X.TorsionCoeff 2

def Full (X : WeierstrassCurve K) [X.IsElliptic] : Prop :=
  ∀ z : Z1 G (X.TorsionCoeff 2),
    H1pi _ _ z ∈ (X.kummerMap 2 (two_unit K)).range ↔ ∀ g ∈ inert K, z.val g = 0

theorem Full.witness (a : Full X) (e : Split X) (o : 2 < p)
    (k : Tame (p := p) s) (j : Generator (p := p) t) (n : T ≠ 0) :
    Witness T s t := by
  obtain ⟨u,w⟩ := other n
  obtain ⟨x,h,r⟩ := onto_line e o j u
  have f := (a x).mpr h
  rw [WeierstrassCurve.range_kummerMap,AddMonoidHom.mem_ker,QuotientAddGroup.mk'_apply,
    explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff] at f
  obtain ⟨P,m⟩ := f
  have c (g) : g • P - P = (x.val g).val := by
    have l := m g
    erw [cocyclesMap1_apply,WeierstrassCurve.torsionCoeffIncl_apply] at l
    exact l
  obtain ⟨Q,l⟩ := (X.kummerShortExact 2 (two_unit K)).proj_surjective P
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply] at l
  have y : (2:ℕ) • (s • Q - Q) = 0 := by
    rw [smul_sub,smul_comm (2:ℕ),l,c,h s k.1]; rfl
  refine ⟨Q,⟨_,AddSubgroup.torsionBy.nsmul_iff.mpr y⟩,u,(add_sub_cancel Q (s • Q)).symm,?_,w⟩
  rw [← two_smul ℕ,l,← sub_eq_iff_eq_add',c,r]

theorem full_of_tests {x y u v : K} (P : X.toAffine.Nonsingular x y)
    (a : X.toAffine.polynomialY.evalEval x y = 0) (Q : X.toAffine.Nonsingular u v)
    (b : X.toAffine.polynomialY.evalEval u v = 0) (n : x ≠ u) (o : 2 < p)
    (k : ∀ z, z ∈ (X.kummerMap 2 (two_unit K)).range ↔
      UnitClass (tests (X.twoTorsionCharacter P a (two_unit K)) z) ∧
      UnitClass (tests (X.twoTorsionCharacter Q b (two_unit K)) z)) : Full X := by
  intro z
  rw [k,projected o,projected o]
  constructor
  · rintro ⟨l,r⟩ s i
    apply Subtype.ext
    rcases (X.twoTorsionCharacter_eq_zero_iff P a (two_unit K)).mp (l s i) with h|h
    · exact h
    rcases (X.twoTorsionCharacter_eq_zero_iff Q b (two_unit K)).mp (r s i) with t|t
    · exact t
    have ne := X.basePointCoeff_injective (h.symm.trans t)
    rw [Point.some.injEq] at ne
    exact (n ne.1).elim
  intro l
  exact ⟨fun g i => by rw [l g i,map_zero],fun g i => by rw [l g i,map_zero]⟩

end OldUnit
end
end CasselsRelations.Arith
