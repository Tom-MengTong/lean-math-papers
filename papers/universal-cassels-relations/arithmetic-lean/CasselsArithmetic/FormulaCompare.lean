module

public import CasselsArithmetic.FormulaNative
public import CasselsArithmetic.FormulaShift
public import CasselsArithmetic.FormulaBase
public import CasselsArithmetic.FormulaOffset
public import CasselsArithmetic.AbsolutePair

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Formula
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

theorem compare_local {F : G → X.PointCoeff} (f : Raised x) (e : ∀ g, (f.f g).val = F g)
    (p : Lift x) {c : MS.LocalBr} (i : Place)
    (h : MS.AtPlace X τ (forget x) (forget y) F c i)
    (z : Z2 G (UnitsCoeff ℚ))
    (b : ∀ g h, z.val (g,h) = weil (residual p f g) (g • y.val h)) :
    ∃ l : Lift (localRep (τ i) x), l.onCurve (FourLift.identity _) ∧
      term (localRep (τ i) y) l (Quarta.loc (τ i) p) = c i -
        ExactSum.base (unitsRepH2Equiv ℚ (H2pi _ _ z)) i := by
  obtain ⟨P,γ,j,r⟩ := h
  have eq : MS.restrictPoint τ i F = fun σ => ((localRaised (τ i) f).f σ).val := by
    funext σ
    unfold MS.restrictPoint
    rw [← e]
    exact (X.coe_torsionCoeffBaseChange (τ i) 4 _).symm
  rw [← at_forget,← at_forget,eq] at j
  obtain ⟨l,u⟩ := from_local _ _ (localRaised (τ i) f) (FourLift.identity _) (fun _ => rfl) P γ j
  obtain ⟨w,h',r'⟩ := restrict_offset (τ i) p f y z b
  have t := shift _ _ (Quarta.loc (τ i) p) (localRaised (τ i) f) w γ r' l u
  rw [r,h'] at t
  exact ⟨_,u.1,t.symm⟩

theorem corrected {s t : S} {v : QZ}
    (u : Absolute.Complete X τ) (e : Rule τ s t v) : Absolute.Evaluation τ s t v := by
  obtain ⟨ξ,ζ,F,⟨x,k,a⟩,⟨y,j,b⟩,h,c,w,supp,rfl⟩ := e
  have eξ : forget x = ξ := funext a
  have eζ : forget y = ζ := funext b
  subst ξ ζ
  obtain ⟨f,d,r⟩ := from_zero x y F h (FourLift.identity _)
  obtain ⟨p⟩ := u s _ k
  obtain ⟨z,hz⟩ := offset p f y r
  let R := unitsRepH2Equiv ℚ (H2pi _ _ z)
  have m : (2:ℕ) • R = 0 :=
    br_two z (fun g h => by rw [hz];exact point_two _ _)
  refine ⟨_,_,p,fun i => c i - ExactSum.base R i,k,j,fun i =>
    compare_local τ f d p i (w i) z hz,?_⟩
  rw [← total_sub supp (ExactSum.finite R),ExactSum.all R m,sub_zero]

theorem equivalent {s t : S} {v : QZ} (u : Absolute.Complete X τ) :
    Rule τ s t v ↔ Absolute.Evaluation τ s t v :=
  ⟨corrected τ u,to_rule τ⟩

theorem old {s t : S} {v : QZ} (u : Absolute.Complete X τ)
    (e : MS.FourValue X τ s t v) :
    toQZ (Absolute.pairing u s t) = v := by
  obtain ⟨_,_,_,_,a,b,h,c,w,r⟩ := e
  exact Absolute.read u (corrected τ u ⟨_,_,_,a,b,h,c,w,r.support,split_total r⟩)

end Formula
end
end CasselsRelations.Arith
