module

public import CasselsArithmetic.SignedTransport
public import CasselsArithmetic.TwistRead

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {r : Row} {D : ℕ} [(E r D).IsElliptic]
  {K : Type} [Field K] [CharZero K] [DecidableEq K]
  (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "X" => E r D

abbrev markedTest (r : Row) (D : ℕ) [(E r D).IsElliptic] :=
  (E r D).twoTorsionCharacter (origin r D) (vertical r D) (two_unit ℚ)

theorem test_bc (t : (X).TorsionCoeff 2) :
    ((X)⁄K).twoTorsionCharacter marked_smooth marked_y (two_unit K)
        ((X).torsionCoeffBaseChange τ 2 t) =
      kummerCoeffBaseChange 2 τ (markedTest r D t) := by
  have b := mark_bc (r := r) (D := D) τ
  apply two_ext (natCard_kummerCoeff (two_unit K))
  rw [test_kernel,← b,← map_zero (kummerCoeffBaseChange 2 τ),
    (roots_inj τ).eq_iff,markedTest,test_kernel]
  change (atTwo τ X t = 0 ∨ atTwo τ X t = atTwo τ X (T r D)) ↔ _
  rw [AddEquiv.map_eq_zero_iff,(atTwo τ X).injective.eq_iff]

theorem test_res (z : Plane.Coh X 2) (u : ℚˣ)
    (e : tests (markedTest r D) z = value u) :
    read r D K ((X).torsionRes τ 2 z) =
      value (Units.map (algebraMap ℚ K : ℚ →* K) u) := by
  have k := explicitMap1_kummerMap 2 τ (two_unit ℚ) u
  unfold value at *
  unfold read readT tests
  unfold tests at e
  erw [← k,← e,explicitCoeff1_eq_explicitMap1,explicitCoeff1_eq_explicitMap1,
    (X).torsionRes_eq_explicitMap1 τ 2]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by ext1 x;exact test_bc τ x) z

theorem local_bit {p : ℕ} [Fact p.Prime] (odd : 2 < p)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    (z : Plane.Coh X 2) {a : ℤ} (j : IsUnit (a:ℤ_[p]))
    (e : ∃ u : ℚˣ, (u:ℚ) = a ∧ tests (markedTest r D) z = value u) :
    read r D ℚ_[p] ((X).torsionRes ι 2 z) = 0 ↔ reading p a = 0 := by
  obtain ⟨u,b,f⟩ := e
  rw [test_res ι z u f,value_zero_iff]
  change IsSquare (algebraMap ℚ ℚ_[p] u.val) ↔ _
  rw [b,map_intCast,← PadicInt.coe_intCast,unit_square odd (j.map PadicInt.toZMod).ne_zero,
    map_intCast]
  simp [reading]


end Signed
end
end CasselsRelations.Arith
