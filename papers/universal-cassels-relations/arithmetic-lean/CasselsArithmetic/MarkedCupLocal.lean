module

public import CasselsArithmetic.MarkedCupPush
public import CasselsArithmetic.QuartaBase

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MarkedCup
open Delta
variable {X Y : WeierstrassCurve ℚ} [X.IsElliptic] [Y.IsElliptic] (m : Mark X Y)
  {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
  {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "Z" => Z1 G V
local notation "T" => localize ι m
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

theorem apply_loc (x : Z) :
    localRep ι (applyTwo m x) = applyTwo T (localRep ι x) := by
  apply Subtype.ext
  funext σ
  change _ = (T).two ((localRep ι x).val σ)
  unfold localRep
  erw [cocyclesMap1_apply,cocyclesMap1_apply,local_two,atMap_base]
  rfl

theorem push_loc (f : Lift x) :
    (Quarta.loc ι (push m f)).a = (push T (Quarta.loc ι f)).a := by
  apply Subtype.ext
  funext σ
  change _ = (T).f ((Quarta.loc ι f).a.val σ)
  unfold Quarta.loc
  erw [cocyclesMap1_apply,cocyclesMap1_apply,local_four]
  rfl

theorem push_cell (f : Lift x) (y : Z)
    (p : Lift (localRep ι x)) (h : p.onCurve T) :
    ∃ b : Lift (localRep ι (applyTwo m x)), b.onCurve (FourLift.identity _) ∧
      term (localRep ι (applyTwo m y)) b (Quarta.loc ι (push m f)) =
        term (localRep ι y) p (Quarta.loc ι f) := by
  rw [apply_loc m ι y]
  have aux {z : Z1 (AbsoluteGaloisGroup K) ((Y⁄K).TorsionCoeff 2)}
      (q : Lift z) (e : z = applyTwo T (localRep ι x))
      (eq : q.a = (push T (Quarta.loc ι f)).a) :
      ∃ b : Lift z, b.onCurve (FourLift.identity _) ∧
        term (applyTwo T (localRep ι y)) b q =
          term (localRep ι y) p (Quarta.loc ι f) := by
    subst z
    have fq : q = push T (Quarta.loc ι f) := by cases q;congr
    rw [fq]
    exact ⟨_,on_target _ p h,term_eq _ _ _ _⟩
  exact aux _ (apply_loc _ _ x) (push_loc m ι f)

end MarkedCup
end
end CasselsRelations.Arith
