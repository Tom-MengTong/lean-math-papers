module

public import CasselsArithmetic.QuartaBase
public import CasselsArithmetic.FourLiftPoint
public import CasselsArithmetic.DeltaTotal

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Absolute
open Delta FourLift Filter
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (τ : Places)
  {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "QZ" => AddCircle (1:ℚ)
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-- Native, unmarked [4]-Selmer cochain formula. The global lift is a
cocycle (so the global correction is zero). The local lifts come from
points. No vanishing at the real place is imposed. -/
def Cells (f : Lift x) (y : Z) (c : MS.LocalBr) : Prop :=
  ∀ v, ∃ b : Lift (localRep (τ v) x), b.onCurve (FourLift.identity _) ∧
    term (localRep (τ v) y) b (Quarta.loc (τ v) f) = c v

def Evaluation (s t : S) (a : QZ) : Prop :=
  ∃ (x y : Z) (f : Lift x) (c : MS.LocalBr),
    H1pi _ _ x = s.val ∧ H1pi _ _ y = t.val ∧ Cells τ f y c ∧ total c = a

theorem cell_exists {s : S} (e : H1pi _ _ x = s.val) (f : Lift x) (y : Z) :
    ∃ c, Cells τ f y c := by
  choose b h using FourLift.local_lift τ s e
  exact ⟨fun v => term (localRep (τ v) y) (b v) (Quarta.loc (τ v) f),
    fun v => ⟨b v,h v,rfl⟩⟩

variable {τ}
theorem cell_unique {s : S} (e : H1pi _ _ y = s.val) {f : Lift x}
    {c d : MS.LocalBr} (a : Cells τ f y c) (b : Cells τ f y d) : c = d := by
  funext v
  obtain ⟨l,u,r⟩ := a v
  obtain ⟨k,w,t⟩ := b v
  rw [← r,← t,← chain _ l k,choice_zero u w (FourLift.kummer τ _ e v),zero_add]

theorem two {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}
    [W.IsElliptic] {z : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)}
    (y : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)) (f g : Lift z) :
    (2:ℕ) • term y f g = 0 := by
  have k : (2:ℕ) • y = 0 := by
    rw [two_nsmul]
    apply Subtype.ext
    funext h
    apply Subtype.ext
    exact (two_nsmul _).symm.trans (AddSubgroup.torsionBy.nsmul_iff.mp (y.val h).property)
  rw [term,← map_nsmul,← map_nsmul,k,map_zero,map_zero]

theorem cell_two {f : Lift x} {c : MS.LocalBr} (e : Cells τ f y c) (v : Place) :
    (2:ℕ) • c v = 0 := by
  obtain ⟨p,_,w⟩ := e v
  rw [← w]
  exact two _ _ _

end Absolute
end
end CasselsRelations.Arith
