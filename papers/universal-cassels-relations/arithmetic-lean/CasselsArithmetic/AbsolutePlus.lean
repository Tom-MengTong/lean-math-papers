module

public import CasselsArithmetic.AbsoluteCells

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

variable {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    {x' y' : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}

omit [X.IsElliptic] in
theorem rep_add (x y : Z) :
    localRep ι (x+y) = localRep ι x + localRep ι y := by
  unfold localRep
  rw [map_add]

/-- Keep the representatives of the left summands fixed before taking
local Kummer differences. -/
theorem cells_left {c d : MS.LocalBr} {f : Lift x} {g : Lift x'}
    (r : Cells τ f y c) (s : Cells τ g y' d)
    (t : H1pi _ _ y = H1pi _ _ y') : Cells τ (plus f g) y (c+d) := by
  intro v
  obtain ⟨p,a,u⟩ := r v
  obtain ⟨q,b,w⟩ := s v
  have j : term (localRep (τ v) y) (plus p q) (plus (Quarta.loc (τ v) f)
      (Quarta.loc (τ v) g)) = (c+d) v := by
    rw [Pi.add_apply,← u,← w,term,term,term,plus_diff,map_add,map_add,AddMonoidHom.add_apply,
      local_class,local_class,t]
  have aux {z : Z1 (AbsoluteGaloisGroup (Loc v)) ((X⁄(Loc v)).TorsionCoeff 2)}
      (k : Lift z) (e : z = localRep (τ v) x + localRep (τ v) x')
      (eq : k.a = (plus (Quarta.loc (τ v) f) (Quarta.loc (τ v) g)).a) :
      ∃ l : Lift z, l.onCurve (FourLift.identity _) ∧
        term (localRep (τ v) y) l k = (c+d) v := by
    subst z
    have ek : k = plus (Quarta.loc (τ v) f) (Quarta.loc (τ v) g) := by
      cases k
      congr
    rw [ek]
    exact ⟨_,plus_curve a b,j⟩
  apply aux _ (rep_add (τ v) x x')
  unfold Quarta.loc plus
  exact map_add _ _ _

theorem cells_right {c d : MS.LocalBr} {f : Lift x}
    {t : S} (e : H1pi _ _ y' = t.val)
    (r : Cells τ f y c) (s : Cells τ f y' d) : Cells τ f (y+y') (c+d) := by
  intro v
  obtain ⟨p,a,u⟩ := r v
  obtain ⟨q,b,w⟩ := s v
  refine ⟨p,a,?_⟩
  have eq : term (localRep (τ v) y') p (Quarta.loc (τ v) f) = d v := by
    rw [← w,← chain _ p q,choice_zero a b (FourLift.kummer τ _ e v),zero_add]
  rw [Pi.add_apply,← u,← eq,rep_add,term,term,term,map_add,map_add]

end Absolute
end
end CasselsRelations.Arith
