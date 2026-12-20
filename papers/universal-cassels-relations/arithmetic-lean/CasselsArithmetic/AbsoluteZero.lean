module

public import CasselsArithmetic.AbsoluteSupport
public import CasselsArithmetic.ExactSumLaw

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

theorem restrict_zero {t : S} (e : H1pi _ _ y = t.val)
    (f g : Lift x) (j : g.onCurve (FourLift.identity X)) {c : MS.LocalBr}
    (h : Cells τ f y c) : total c = 0 := by
  have k : c = ExactSum.base (term y g f) := by
    funext v
    obtain ⟨p,hp,r⟩ := h v
    rw [← r,← chain _ p (Quarta.loc (τ v) g),
      choice_zero hp (as_point _ _ j) (FourLift.kummer τ _ e v),zero_add,loc_term]
    rfl
  rw [k]
  exact ExactSum.all _ (two _ _ _)

theorem on_points {s t : S} {u : QZ}
    (e : Evaluation τ s t u) (h : s.val ∈ (X.kummerMap 2 (two_unit ℚ)).range) :
    u = 0 := by
  obtain ⟨x,y,f,c,ex,ey,i,rfl⟩ := e
  have p : point (FourLift.identity X) x :=
    (FourLift.ordinary _).mpr (ex.symm ▸ h)
  obtain ⟨g,j⟩ := exists_lift _ p
  exact restrict_zero τ ey f g j i

theorem left_zero {t : S} {u : QZ} (e : Evaluation τ 0 t u) : u = 0 :=
  on_points τ e (zero_mem _)

theorem right_zero {s : S} {u : QZ} (e : Evaluation τ s 0 u) : u = 0 := by
  obtain ⟨x,y,f,c,_,ey,h,rfl⟩ := e
  have k : c = 0 := by
    funext v
    obtain ⟨b,_,r⟩ := h v
    rw [← r,term,local_class,ey,AddSubgroup.coe_zero,map_zero,map_zero]
    rfl
  have g (p : Nat.Primes) : MS.finiteInv 0 p = 0 := by rw [ExactSum.finite_zero];rfl
  rw [k,total,Pi.zero_apply,map_zero,zero_add]
  simp only [g,finsum_zero]

end Absolute
end
end CasselsRelations.Arith
