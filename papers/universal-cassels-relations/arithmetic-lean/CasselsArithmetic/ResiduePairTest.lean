module

public import TauCeti.NumberTheory.LocalField.Unramified.Kummer
public import TauCeti.NumberTheory.LocalField.Padic

public import CasselsArithmetic.TraceCriteria
public import CasselsArithmetic.ScaleGood
public import CasselsArithmetic.TwistCross

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ResiduePair
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [ppr : Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "G" => AbsoluteGaloisGroup R
local notation "U" => KummerCoeff R 2
local notation "C" => Z1 G U

theorem fixed (s : G) (x : U) : s • x = x := by
  apply two_ext (natCard_kummerCoeff (two_unit R))
  exact smul_eq_zero_iff_eq _

theorem inj :
    Function.Injective (H1pi G U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  change (x : H1 G U) = 0 at e
  rw [H1pi_eq_zero_iff,mem_B1_iff] at e
  obtain ⟨a,h⟩ := e
  apply Subtype.ext
  funext g
  exact (h g).symm.trans (sub_eq_zero.mpr (fixed _ _))

theorem test_inert (x : C) :
    explicitRes1 G U (inert R) (H1pi _ _ x) = 0 ↔ ∀ s ∈ inert R, x.val s = 0 := by
  change explicitRes1 G U (inert R) (x : H1 G U) = 0 ↔ _
  rw [explicitRes1_mk,H1pi_eq_zero_iff,mem_B1_iff]
  simp only [groupCohomology.IsCoboundary₁,cocyclesMap1_apply,AddMonoidHom.id_apply,
    ContinuousMonoidHom.subgroupSubtype_apply]
  constructor
  · rintro ⟨a,e⟩ s h
    exact (e ⟨s,h⟩).symm.trans (sub_eq_zero.mpr (fixed s a))
  intro e
  exact ⟨0,fun g => (sub_eq_zero.mpr (fixed g.val 0)).trans (e g.val g.property).symm⟩

theorem inert_value (odd : 2 < p) (v : Rˣ) :
    explicitRes1 G U (inert R) (value v) = 0 ↔ (2:ℤ) ∣ (v:R).valuation := by
  have cp : ¬p ∣ 2 := fun t => odd.not_ge (Nat.le_of_dvd (by decide) t)
  have h : ¬ringChar 𝓀[R] ∣ 2 := by
    rw [← CharP.cast_eq_zero_iff 𝓀[R] (ringChar 𝓀[R])]
    exact padic_residue_ne_zero cp
  simpa only [value,inert,Padic.toAdd_normalizedValuation_eq_valuation,Nat.cast_ofNat]
    using explicitRes1_kummerMap_eq_zero_iff R (two_unit R) h v

def Generator (t : G) : Prop :=
  (Subgroup.closure (insert t (inert R : Set G))).topologicalClosure = ⊤

def Tame (s : G) : Prop :=
  s ∈ inert R ∧ ∀ x : C, x.val s = 0 → ∀ a ∈ inert R, x.val a = 0

end ResiduePair
end
end CasselsRelations.Arith
