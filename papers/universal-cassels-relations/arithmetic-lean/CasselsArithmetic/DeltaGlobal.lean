module

public import CasselsArithmetic.DeltaTotal
public import CasselsArithmetic.DeltaRestrict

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

/-- A global cochain choice and its local corrected representatives.
All four-torsion data use the reference coordinates. -/
structure Data (x y : S) where
  z : Z1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)
  w : Z1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)
  left : H1pi _ _ z = x.val
  right : H1pi _ _ w = y.val
  f : Raised z
  κ : AbsoluteGaloisGroup ℚ × AbsoluteGaloisGroup ℚ → UnitsCoeff ℚ

variable {x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2}

def Summands (a : Data τ x y) (c : MS.LocalBr) : Prop :=
  corrects a.f a.w a.κ (rows h k hg) ∧
  ∀ v, ∃ b γ, corrected (localRaised (τ v) a.f) (localRep (τ v) a.w)
    (localCorrection (τ v) a.κ) (localize (τ v) (rows h k hg)) b γ ∧
    unitsRepH2Equiv _ (H2pi _ _ γ) = c v

omit [(Xcurve r D).IsElliptic] in
theorem rep_at (a : Data τ x y) (v : Place) :
    Rep τ x v (localRep (τ v) a.z) ∧ Rep τ y v (localRep (τ v) a.w) := by
  unfold Rep
  rw [local_class,local_class,a.left,a.right]
  exact ⟨rfl,rfl⟩

theorem together {a : Data τ x y} {c d : MS.LocalBr}
    (p : Summands h k hg τ a c) (q : Summands h l hg τ a d) :
    Joint h k l hg τ x y c d := by
  intro v
  obtain ⟨b,γ,i,j⟩ := p.2 v
  obtain ⟨b',η,i',j'⟩ := q.2 v
  exact ⟨_,_,_,_,b,b',γ,η,(rep_at τ a v).1,(rep_at τ a v).2,i,i',j,j'⟩

include al cr ct wr wt in
theorem move {a : Data τ x y} {c : MS.LocalBr} (p : Summands h k hg τ a c) :
    ∃ d, Summands h l hg τ a d := by
  have loc (v : Place) : ∃ b γ, corrected (localRaised (τ v) a.f) (localRep (τ v) a.w)
      (localCorrection (τ v) a.κ) (localize (τ v) (rows h l hg)) b γ := by
    obtain ⟨b,i⟩ := exists_lift _
      (on_row h l hg al cr ct wr wt τ x v (rep_at τ a v).1)
    obtain ⟨b',γ,j,_⟩ := p.2 v
    exact ⟨b,extend _ _ _ _ _ j i⟩
  choose b γ e using loc
  exact ⟨fun v => unitsRepH2Equiv _ (H2pi _ _ (γ v)),
    (common _ _ _ _ _).mp p.1,fun v => ⟨b v,γ v,e v,rfl⟩⟩

include al cr ct wr wt in
/-- A single reference evaluation supplies evaluations on all other
eligible rows using the very same global correction. -/
theorem move_total {a : Data τ x y} {c : MS.LocalBr}
    (p : Summands h k hg τ a c) (u : Function.HasFiniteSupport (MS.finiteInv c)) :
    ∃ d, Summands h l hg τ a d ∧ Function.HasFiniteSupport (MS.finiteInv d) ∧
      Relative h k l hg τ x y (total c - total d) := by
  obtain ⟨d,e⟩ := move h k l hg al cr ct wr wt τ p
  have j := together h k l hg τ p e
  have v := finite_profile h k l hg τ (joint_profile h k l hg τ j)
  have eq : MS.finiteInv d = MS.finiteInv c - MS.finiteInv (fun i => c i - d i) := by
    funext b
    let _ : Fact b.val.Prime := ⟨b.property⟩
    change invMap ℚ_[b.val] (d (finitePlace b.val)) = invMap ℚ_[b.val] (c (finitePlace b.val)) -
      invMap ℚ_[b.val] (c (finitePlace b.val) - d (finitePlace b.val))
    erw [map_sub,sub_sub_cancel]
  have w : Function.HasFiniteSupport (MS.finiteInv d) := eq.symm ▸ u.sub v
  exact ⟨d,e,w,joint_sum h k l hg τ j u w⟩

end Delta
end
end CasselsRelations.Arith
