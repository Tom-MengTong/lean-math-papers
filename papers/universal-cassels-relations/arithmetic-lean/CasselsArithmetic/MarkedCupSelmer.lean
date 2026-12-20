module

public import CasselsArithmetic.MarkedCupPush
public import CasselsArithmetic.EveryPlaceAdd

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MarkedCup
open Primes CasselsRelations.Frame Delta
variable {r s : Row} {D : ℕ} {g : Closure}
  [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {o : Old I}
  (h : Good r D) (k : Good s D) (hg : g^2 = 5)
  (a : Admissible o D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s) (τ : Places)
local notation "X" => Xcurve r D
local notation "Y" => Xcurve s D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "T" => WeierstrassCurve.selmerGroup (Xcurve s D) (L := Loc) τ 2
local notation "Z" => Z1 (AbsoluteGaloisGroup ℚ) (WeierstrassCurve.TorsionCoeff (Xcurve r D) 2)
local notation "m" => rows h k hg
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def carry (h : Good r D) (k : Good s D) (hg : g^2 = 5)
    (a : Admissible o D) (c : Certified r o.d) (b : Certified s o.d)
    (v : covered o r) (w : covered o s) (τ : Places) :
    WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2 ≃+
    WeierstrassCurve.selmerGroup (Xcurve s D) (L := Loc) τ 2 := by
  let u := explicitCoeff1 _ _ (matchTwo h k hg) continuous_of_discreteTopology
  have bij : Function.Bijective u := explicitCoeff1_bijective _ _ (matchTwo_bijective h k hg)
  have t := EveryPlace.transport h k hg a c b v w τ
  let j : (Xcurve r D).selmerGroup (L := Loc) τ 2 →+ (Xcurve s D).selmerGroup (L := Loc) τ 2 :=
    { toFun x := ⟨u x.val,(t x.val).mpr x.property⟩
      map_zero' := Subtype.ext (map_zero u)
      map_add' x y := Subtype.ext (map_add u _ _) }
  refine AddEquiv.ofBijective j ⟨fun _ _ e => Subtype.ext (bij.1 (congrArg Subtype.val e)),?_⟩
  intro y
  obtain ⟨z,ez⟩ := bij.2 y.val
  exact ⟨⟨z,(t z).mp (ez.symm ▸ y.property)⟩,Subtype.ext ez⟩

theorem carry_class (x : S) {z : Z} (e : H1pi _ _ z = x.val) :
    H1pi _ _ (applyTwo m z) = (carry h k hg a c b v w τ x).val := by
  rw [apply_class,e]
  rfl

theorem carry_self (x : S) : carry h h hg a c c v v τ x = x := by
  obtain ⟨z,e⟩ := QuotientAddGroup.mk'_surjective _ x.val
  apply Subtype.ext
  rw [← carry_class h h hg a c c v v τ x e]
  have p : applyTwo (rows h h hg) z = z := by
    apply Subtype.ext
    funext σ
    change (rows h h hg).two (z.val σ) = z.val σ
    apply inj _
    rw [Mark.on_two]
    simp only [rows,matchFour,Frame4.compare,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rw [p]; exact e

end MarkedCup
end
end CasselsRelations.Arith
