module

public import CasselsArithmetic.CoordinateFive

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Coordinate
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 50000

open QuotientAddGroup
open GlobalTag Atlas
variable {τ : Places}
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2


open Flexible
set_option Elab.async false

theorem functional {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (L : AddSubgroup V) (Z : AddSubgroup (V × W))
    (zero : ∀ (x : V) (u : W), x ∈ L → (x,u) ∈ Z → u = 0)
    (x y : V) (u v : W) (e : mk' L x = mk' L y)
    (a : (x,u) ∈ Z) (b : (y,v) ∈ Z) : u = v := by
  have eq : (x : V ⧸ L) = y := e
  exact sub_eq_zero.mp (zero (x-y) (u-v) (QuotientAddGroup.eq_iff_sub_mem.mp eq) (Z.sub_mem a b))

variable [(Xcurve r D).IsElliptic]
include s

theorem zero_label (x : S) (u : J → F)
    (e : x ∈ line h τ) (p : (x,u) ∈ graph s r τ) : u = 0 := by
  have m : Primary (r := r) (D := D) x.val (scalar q 0 0 u) := p.1
  obtain ⟨v,hv,z⟩ := m
  have f : x = 0 ∨ x = torsion h τ := e
  rcases f with rfl|rfl
  · have t : tests (markedTest r D) (0:S).val = value 1 := by simp [value]
    exact support_zero s.sp 0 u hv (v := 1) (Or.inl rfl) (z.symm.trans t)
  obtain ⟨w,hw,ew⟩ := marked h τ
  exact support_zero s.sp 0 u hv (v := w) (Or.inr hw) (z.symm.trans ew)

/-- Removal of 5 does not discard any of the split coordinates. -/
theorem unique (x y : S) (u v : J → F)
    (e : mk' (line h τ) x = mk' (line h τ) y)
    (a : labels D q r τ (x,u)) (b : labels D q r τ (y,v)) : u = v :=
  functional (line h τ) (graph s r τ) (zero_label h s) x y u v e a b

end Coordinate
end
end CasselsRelations.Arith
