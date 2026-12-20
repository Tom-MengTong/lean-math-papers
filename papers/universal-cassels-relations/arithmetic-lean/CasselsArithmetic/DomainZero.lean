module

public import CasselsArithmetic.FlexibleNormalize
public import CasselsArithmetic.CoordinatePrimary

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Domain
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000

open QuotientAddGroup GlobalTag Atlas Flexible
variable {τ : Places}
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2

include h in
theorem from_isogeny [(Xcurve r D).IsElliptic] [(Y).IsElliptic]
    (ψ : Isogeny (Xcurve r D).toAffine (Y).toAffine) (d : ψ.degree = 2)
    (x : S) (zero : tests (markedTest r D) x.val = 0) :
    ∃ z, toOrdinary τ d (ψ.selmerGroupToTorsion (L := Loc) τ z) = x := by
  obtain ⟨ξ,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans (ψ.degree_dual.trans d))
    (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨w,rfl⟩ := inverse d x
  have e : ψ.selmerGroupTorsionToDual (L := Loc) τ w = 0 := by
    apply readSel_inj ψ.dual τ ξ i
    rw [map_zero,projection_read h ψ τ d ξ i,← toTwo_read d]
    rw [toOrdinary_apply] at zero
    exact zero
  obtain ⟨z,eq⟩ :=
    (ψ.exact_selmerGroupToTorsion_selmerGroupTorsionToDual (L := Loc) τ w).mp e
  exact ⟨z,congrArg _ eq⟩

end Domain
end
end CasselsRelations.Arith
