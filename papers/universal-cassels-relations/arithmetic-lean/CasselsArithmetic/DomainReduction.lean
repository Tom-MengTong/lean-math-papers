module

public import CasselsArithmetic.FlexibleInjection
public import CasselsArithmetic.BalanceSize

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

/-- Two isogeny Selmer classes have the same ordinary image modulo
the marked torsion line exactly when they agree in the reduced group. -/
theorem reduced_eq [(Xcurve r D).IsElliptic] [(Y).IsElliptic]
    (ψ : Isogeny (Xcurve r D).toAffine (Y).toAffine) (d : ψ.degree = 2)
    (y z : ψ.selmerGroup (L := Loc) τ) :
    let p := (mk' (line h τ)).comp
      ((toOrdinary (b := r) (D := D) τ d).comp (ψ.selmerGroupToTorsion (L := Loc) τ))
    p y = p z ↔ (y : Reduced ψ τ h.only_two.1) = z := by
  intro p
  rw [← sub_eq_zero,← map_sub,QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · intro e
    exact killed h ψ d _ e
  intro e
  have i : y-z ∈ (ψ.selmerGroupToTorsion (L := Loc) τ).ker := by
    rw [(marked_sequence ψ (L := Loc) τ d h.only_two.2 h.only_two.1).2.1]
    exact e
  have z₀ := AddMonoidHom.mem_ker.mp i
  simp only [p,AddMonoidHom.comp_apply,z₀,map_zero]

end Domain
end
end CasselsRelations.Arith
