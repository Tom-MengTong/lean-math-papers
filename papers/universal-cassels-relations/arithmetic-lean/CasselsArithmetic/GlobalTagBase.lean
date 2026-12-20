module

public import CasselsArithmetic.GlobalTagPrimary

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace GlobalTag
open Primes CasselsRelations.Frame
open Mixed ResiduePair
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "X" => Xcurve r D
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "Z" => Z1 G U
local notation "T₀" => T r D
local notation "P₀" => globalLabel h hg
local notation "x₁" => test (Pnz h hg)
local notation "x₂" => test (Tnz r D)
local notation "base" => H1 G U
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000


variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2
local notation "L" => ((Xcurve r D)⁄K)
local notation "res" => WeierstrassCurve.torsionRes (Xcurve r D) τ 2
local notation "B" => WeierstrassCurve.twoTorsionCharacter L marked_smooth marked_y (two_unit K)

theorem check_char (x : U) : B (π x) = kummerCoeffBaseChange 2 τ (markedTest r D x) := by
  obtain ⟨t,u,v⟩ := mark_bc (r := r) (D := D) τ
  have e : t = T₀ := intoFour_inj _ (u.trans (origin_into r D).symm)
  rw [e] at v
  apply two_ext (natCard_kummerCoeff (two_unit K))
  rw [tower_char τ marked_smooth marked_y v,← map_zero (kummerCoeffBaseChange 2 τ),
      (roots_inj τ).eq_iff,markedTest,test_kernel]

theorem restrict_test (x : base) :
    fstRead r D K (res x) = explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ)
      (kummerCoeffBaseChange 2 τ) continuous_of_discreteTopology
      (kummerCoeffBaseChange_smul 2 τ) (tests (markedTest r D) x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [fstRead,readT,tests,tests]
    erw [(X).torsionRes_eq_explicitMap1 τ 2,explicitMap1_mk,explicitCoeff1_mk,
      explicitCoeff1_mk,explicitMap1_mk]
    apply congrArg (fun y : Z1 (AbsoluteGaloisGroup K) (KummerCoeff K 2) =>
      (y : H1 (AbsoluteGaloisGroup K) (KummerCoeff K 2)))
    apply Subtype.ext
    funext σ
    erw [cocyclesMap1_apply,cocyclesMap1_apply,cocyclesMap1_apply,cocyclesMap1_apply]
    exact check_char τ _

variable {a : ℤ} {x : H1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)}

theorem Primary.localize (m : Primary x a) :
    ∃ u : Kˣ, (u:K) = a ∧ fstRead r D K (res x) = value u := by
  obtain ⟨v,p,q⟩ := m
  refine ⟨Units.map (algebraMap ℚ K : ℚ →* K) v,?_,?_⟩
  · change algebraMap ℚ K (v:ℚ) = _
    rw [p,map_intCast]
  rw [restrict_test,q]
  exact explicitMap1_kummerMap 2 τ (two_unit ℚ) v

theorem Secondary.localize (m : Secondary x a) : fstRead r D K (res x) = 0 := by
  rw [restrict_test,m.zero,map_zero]

end GlobalTag
end
end CasselsRelations.Arith
