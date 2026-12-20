module

public import CasselsArithmetic.AbsoluteCells
public import CasselsArithmetic.QuartaLocal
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

/-- Every diagonal value is the full sum of one global quartic theta
obstruction. In particular there is no residual dyadic sign to posit. -/
theorem diagonal (a : X.a₁ = 0) (b : X.a₃ = 0) {s : S} {u : QZ}
    (e : Evaluation τ s s u) : u = 0 := by
  obtain ⟨x,y,f,c,ex,ey,h,rfl⟩ := e
  have k : c = ExactSum.base ((Quarta.build a b).obstruction f.a) := by
    funext v
    obtain ⟨p,i,t⟩ := h v
    have l : term (localRep (τ v) y) p (Quarta.loc (τ v) f) =
        term (localRep (τ v) x) p (Quarta.loc (τ v) f) := by
      rw [term,term,local_class,local_class,ey,ex]
    have a' : (X⁄(Loc v)).a₁ = 0 := by
      change algebraMap ℚ (Loc v) X.a₁ = 0
      rw [a,map_zero]
    have b' : (X⁄(Loc v)).a₃ = 0 := by
      change algebraMap ℚ (Loc v) X.a₃ = 0
      rw [b,map_zero]
    rw [← t,l,ExactSum.base,Quarta.at_local a b (τ v) a' b' f]
    exact Quarta.diagonal a' b' _ _ i
  have d := cell_two h
  rw [k] at d ⊢
  exact ExactSum.all _ (ExactSum.kill _ d)

end Absolute
end
end CasselsRelations.Arith
