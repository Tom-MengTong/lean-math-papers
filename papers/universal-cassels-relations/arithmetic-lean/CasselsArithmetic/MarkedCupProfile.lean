module

public import CasselsArithmetic.MarkedCupLocal
public import CasselsArithmetic.EveryPlaceAdd
public import CasselsArithmetic.AbsoluteCells
public import CasselsArithmetic.DeltaAnchor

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

include a c b v w in
theorem profile {x y : S} {z t : Z} (ex : H1pi _ _ z = x.val)
    (ey : H1pi _ _ t = y.val) {f : Lift z} {d : MS.LocalBr}
    (l : Absolute.Cells τ f t d) :
    ∃ e, Absolute.Cells τ (push m f) (applyTwo m t) e ∧
      Profile h h k hg τ x y (fun i => d i - e i) := by
  have rx (i : Place) : Delta.Rep τ x i (localRep (τ i) z) := by
    unfold Delta.Rep
    rw [local_class,ex]
  have ry (i : Place) : Delta.Rep τ y i (localRep (τ i) t) := by
    unfold Delta.Rep
    rw [local_class,ey]
  choose q hq using fun i => exists_lift _
    (EveryPlace.on_row h k hg a c b v w τ x i (rx i))
  let e : MS.LocalBr := fun i => term (localRep (τ i) t) (q i) (Quarta.loc (τ i) f)
  refine ⟨e,fun i => push_cell m (τ i) f t (q i) (hq i),?_⟩
  intro i y₁ y₂ i₁ i₂
  obtain ⟨p,⟨P,hP⟩,ep⟩ := l i
  have up : p.onCurve (localize (τ i) (rows h h hg)) := by
    refine ⟨P,fun σ => ?_⟩
    rw [local_self]
    exact hP σ
  have val : Value (localize (τ i) (rows h h hg)) (localize (τ i) m)
      (localRep (τ i) z) (localRep (τ i) t) (d i - e i) := by
    refine ⟨p,q i,up,hq i,?_⟩
    exact eq_sub_iff_add_eq.mpr ((chain _ p (q i) (Quarta.loc (τ i) f)).trans ep)
  exact val.congr (Eq.trans (rx i) (Eq.symm i₁)) (Eq.trans (ry i) (Eq.symm i₂))

end MarkedCup
end
end CasselsRelations.Arith
