module

public import CasselsArithmetic.DeltaGlobal
public import CasselsArithmetic.DeltaZero

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
open Primes CasselsRelations.Frame
variable {r s t : Row} {D : ℕ} {g : Closure}
  [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic] [(Xcurve t D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {q : Site n I → ℕ}
  (h : Good r D) (k : Good s D) (l : Good t D) (hg : g^2 = 5)
  (al : Aligned o L q D) (cr : Certified r o.d) (cs : Certified s o.d) (ct : Certified t o.d)
  (wr : covered o r) (ws : covered o s) (wt : covered o t) (τ : Places)
local notation "X" => Xcurve r D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2

theorem local_self (v : Place) (z : (X⁄(Loc v)).TorsionCoeff 4) :
    (localize (τ v) (rows h h hg)).f z = z := by
  simp only [localize,rows,matchFour,Frame4.compare,AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply]

variable {x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2}

omit [(Xcurve r D).IsElliptic] in
theorem forget_local (v : Place) (z : Z1 (AbsoluteGaloisGroup ℚ) ((X).TorsionCoeff 2)) :
    forget (localRep (τ v) z) = MS.restrictPoint τ v (forget z) := by
  funext σ
  unfold forget localRep MS.restrictPoint
  erw [cocyclesMap1_apply]
  exact (X).coe_torsionCoeffBaseChange (τ v) 2 _

set_option maxHeartbeats 1000000 in
theorem anchor {b : AddCircle (1:ℚ)} (p : MS.FourValue X τ x y b) :
    ∃ (a : Data τ x y) (c : MS.LocalBr), a.κ = 0 ∧ Summands h h hg τ a c ∧ MS.Total c b := by
  obtain ⟨_,ξ,ζ,f,⟨z,i,r⟩,⟨w,j,s⟩,e,c,u,v⟩ := p
  have er : forget z = ξ := funext r
  have es : forget w = ζ := funext s
  subst ξ ζ
  obtain ⟨F,t,d⟩ := from_zero z w f e (rows h h hg)
  refine ⟨⟨z,w,i,j,F,0⟩,c,rfl,⟨d,fun v => ?_⟩,v⟩
  obtain ⟨P,γ,a,k⟩ := u v
  have eq : MS.restrictPoint τ v f = fun σ => ((localRaised (τ v) F).f σ).val := by
    funext σ
    unfold MS.restrictPoint
    rw [← t]
    exact ((X).coe_torsionCoeffBaseChange (τ v) 4 _).symm
  rw [← forget_local,← forget_local,eq] at a
  obtain ⟨l,w⟩ := from_local _ _ (localRaised (τ v) F) _ (local_self h hg τ v) P γ a
  have zero : localCorrection (τ v) 0 = 0 := by funext p; simp [localCorrection]
  refine ⟨l,γ,?_,k⟩
  rw [← zero] at w
  exact w

include al cr ct wr wt in
theorem anchored {b : AddCircle (1:ℚ)} (p : MS.FourValue X τ x y b) :
    ∃ (a : Data τ x y) (c d : MS.LocalBr), a.κ = 0 ∧ Summands h h hg τ a c ∧
      MS.Total c b ∧ Summands h l hg τ a d ∧ Function.HasFiniteSupport (MS.finiteInv d) ∧
      Relative h h l hg τ x y (b - total d) := by
  obtain ⟨a,c,i,j,k⟩ := anchor h hg τ p
  obtain ⟨d,u,v,w⟩ := move_total h h l hg al cr ct wr wt τ j k.support
  rw [split_total k] at w
  exact ⟨a,c,d,i,j,k,u,v,w⟩

end Delta
end
end CasselsRelations.Arith
