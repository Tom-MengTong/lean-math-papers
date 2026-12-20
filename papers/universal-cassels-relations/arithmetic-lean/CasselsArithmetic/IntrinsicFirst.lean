module

public import CasselsArithmetic.AtlasAnchor
public import CasselsArithmetic.AtlasPhi

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Intrinsic
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 60000

open Atlas GlobalTag

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b


local notation "QZ" => AddCircle (1:ℚ)
local notation "toQZ" => ZMod.toRatAddCircle 2

/-- Evaluation on the i-th curve by the cochain rule, using the
marking on the two-torsion. The lifts live on the ordinary Selmer group. -/
def Eval (i : I) (x y : Pure t) (v : QZ) : Prop :=
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  ∃ a b' : S, Atlas.project t a = x ∧ Atlas.project t b' = y ∧
    Formula.Rule τ (move t i a) (move t i b') v

def first (i : I) (x y : Pure t) := Atlas.phi t (Pi.single i 1) x y

theorem lift (i : I) (x y : S) :
    first t i (Atlas.project t x) (Atlas.project t y) = native t i x y :=
  (pull t _ x y).trans (atPair_unit t x y i)

theorem single (i : I) (x y : Pure t) (v : QZ) :
    Eval t i x y v ↔ toQZ (first t i x y) = v := by
  constructor
  · rintro ⟨a,d,rfl,rfl,h⟩
    rw [lift]
    exact (characterized t i a d v).mp h
  obtain ⟨a,rfl⟩ := onto t x
  obtain ⟨d,rfl⟩ := onto t y
  rw [lift]
  exact fun h => ⟨a,d,rfl,rfl,(characterized t i a d v).mpr h⟩

theorem one_value (i : I) (x y : Pure t) : ∃! v, Eval t i x y v := by
  simp only [single]
  exact ⟨_,rfl,fun _ e => e.symm⟩

theorem sum (u : U) (x y : Pure t) :
    Atlas.phi t u x y = ∑ i : Trace.Pick u, first t i.val x y := by
  obtain ⟨a,rfl⟩ := onto t x
  obtain ⟨d,rfl⟩ := onto t y
  simp only [pull,atPair_apply,lift]

/-- The sum used by the main theorems agrees with the sum obtained
by any evaluations of the defining cochain formula. -/
theorem canonical (L : I → Pure t → Pure t → F)
    (e : ∀ i x y, Eval t i x y (toQZ (L i x y))) (u : U) (x y : Pure t) :
    Atlas.phi t u x y = ∑ i : Trace.Pick u, L i.val x y := by
  rw [sum]
  exact Finset.sum_congr rfl fun i _ =>
    ZMod.toRatAddCircle_injective 2 ((single t i.val x y _).mp (e i.val x y))

end Intrinsic
end
end CasselsRelations.Arith
