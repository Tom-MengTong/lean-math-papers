import ZSAxes
import CasselsArithmetic.Transport
import CasselsArithmetic.PlaneIndex

/-! Two scalar coordinates for a split torsion plane, functorial in a
chosen extension of the ground field embedding. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Patch
open Plane Mixed

variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
local notation "G" => AbsoluteGaloisGroup K
local notation "M" => KummerCoeff K 2
local notation "V" => X.TorsionCoeff 2

structure Flat (X : WeierstrassCurve K) where
  a : X.TorsionCoeff 2
  b : X.TorsionCoeff 2
  pa : a ≠ 0
  pb : b ≠ 0
  ne : a ≠ b
  fixed : ∀ (s : AbsoluteGaloisGroup K) (x : X.TorsionCoeff 2), s • x = x

variable (D : Flat X)

omit [X.IsElliptic] [CharZero K] in
include D in
theorem Flat.torsion [DecidableEq K] : Function.Bijective (X.baseTorsionCoeff 2) :=
  ⟨X.baseTorsionCoeff_injective _,fun v =>
    X.exists_baseTorsionCoeff_eq_of_forall_smul_eq (fun s => D.fixed s v)⟩

include D in
theorem Flat.four [DecidableEq K] :
    Nat.card (AddSubgroup.torsionBy X.toAffine.Point (↑(2:ℕ))) = 4 := by
  rw [Nat.card_congr (Equiv.ofBijective _ D.torsion),X.natCard_torsionCoeff (two_unit K)]
  rfl

omit [X.IsElliptic] in
theorem unit_fixed (s : G) (m : M) : s • m = m :=
  two_ext (natCard_kummerCoeff (two_unit K)) (by simp)

def Flat.project (D : Flat X) (x : V) : V →+[G] M where
  toAddMonoidHom := X.torsionCoeffWeilPairing 2 (two_unit K) x
  map_smul' s v := by rw [D.fixed,unit_fixed]

abbrev Flat.extract (D : Flat X) (x : V) := tests (W:=X) (D.project x)

theorem Flat.kernel (x : V) (n : x ≠ 0) (v : V) :
    D.project x v = 0 ↔ v = 0 ∨ v = x := by
  change X.torsionCoeffWeilPairing 2 (two_unit K) x v = 0 ↔ _
  rw [chip_weil n]
  simp [Mixed.lineChip,mu2NegOne_ne_zero]; tauto

theorem Flat.inject : Function.Injective (fun x : V => (D.project D.a x, D.project D.b x)) := by
  intro x y e
  obtain ⟨ea,eb⟩ := Prod.mk.inj e
  rw [←sub_eq_zero,←map_sub,D.kernel _ D.pa] at ea
  rw [←sub_eq_zero,←map_sub,D.kernel _ D.pb] at eb
  exact sub_eq_zero.mp (ea.resolve_right (fun h => D.ne
    (h.symm.trans (eb.resolve_left (by rw [h]; exact D.pa)))))

def Flat.grid (D : Flat X) : V ≃+ M × M := by
  have u := natCard_kummerCoeff (two_unit K)
  let _ : Finite M := Nat.finite_of_card_ne_zero (by rw [u];decide)
  refine AddEquiv.ofBijective ((D.project D.a).toAddMonoidHom.prod
    (D.project D.b).toAddMonoidHom) ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨D.inject,?_⟩)
  rw [Nat.card_prod,X.natCard_torsionCoeff (two_unit K),u]
  rfl

theorem Flat.separates (x y : Coh X 2)
    (a : D.extract D.a x = D.extract D.a y)
    (b : D.extract D.b x = D.extract D.b y) : x = y := by
  rw [←sub_eq_zero,← map_sub] at a b
  rw [←sub_eq_zero]
  generalize x-y = w at *
  induction w using QuotientAddGroup.induction_on with
  | _ z =>
    have h : z = 0 := by
      apply Subtype.ext
      funext s
      apply D.inject
      exact Prod.ext ((test_zero (W:=X) _ z a s).trans (map_zero _).symm)
        ((test_zero (W:=X) _ z b s).trans (map_zero _).symm)
    rw [h,QuotientAddGroup.mk_zero]

#print axioms Flat.four
#print axioms Flat.separates
end FourSelmer.Patch
