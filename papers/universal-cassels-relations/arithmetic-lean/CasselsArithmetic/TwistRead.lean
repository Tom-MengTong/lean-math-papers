module

public import CasselsArithmetic.TwistTests

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

variable {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic]
  {K : Type} [Field K] [CharZero K] [DecidableEq K]
  (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "X" => Xcurve r D

theorem test_bc (t : (X).TorsionCoeff 2) :
    ((X)⁄K).twoTorsionCharacter marked_smooth marked_y (two_unit K)
        ((X).torsionCoeffBaseChange τ 2 t) =
      kummerCoeffBaseChange 2 τ (markedTest r D t) := by
  obtain ⟨x,q,b⟩ := mark_bc (r := r) (D := D) τ
  have l : x = (X).twoTorsionCoeff (originX r D) (originY r D) :=
    intoFour_inj _ (q.trans (origin_into _ _).symm)
  apply two_ext (natCard_kummerCoeff (two_unit K))
  rw [test_kernel,← b,← map_zero (kummerCoeffBaseChange 2 τ),
    (roots_inj τ).eq_iff,markedTest,test_kernel,← l]
  change (atTwo τ X t = 0 ∨ atTwo τ X t = atTwo τ X x) ↔ _
  rw [AddEquiv.map_eq_zero_iff,(atTwo τ X).injective.eq_iff]

theorem test_res (z : Plane.Coh X 2) (u : ℚˣ)
    (e : tests (markedTest r D) z = value u) :
    fstRead r D K ((X).torsionRes τ 2 z) =
      value (Units.map (algebraMap ℚ K : ℚ →* K) u) := by
  have k := explicitMap1_kummerMap 2 τ (two_unit ℚ) u
  unfold value at *
  unfold fstRead readT tests
  unfold tests at e
  erw [← k,← e,explicitCoeff1_eq_explicitMap1,explicitCoeff1_eq_explicitMap1,
    (X).torsionRes_eq_explicitMap1 τ 2]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by ext1 x;exact test_bc τ x) z

theorem local_bit {p : ℕ} [Fact p.Prime] (odd : 2 < p)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    (z : Plane.Coh X 2) {a : ℤ} (j : IsUnit (a:ℤ_[p]))
    (e : ∃ u : ℚˣ, (u:ℚ) = a ∧ tests (markedTest r D) z = value u) :
    fstRead r D ℚ_[p] ((X).torsionRes ι 2 z) = 0 ↔ reading p a = 0 := by
  obtain ⟨u,b,f⟩ := e
  rw [test_res ι z u f,value_zero_iff]
  change IsSquare (algebraMap ℚ ℚ_[p] u.val) ↔ _
  rw [b,map_intCast,← PadicInt.coe_intCast,unit_square odd (j.map PadicInt.toZMod).ne_zero,
    map_intCast]
  simp [reading]

end Twist
end
end CasselsRelations.Arith
