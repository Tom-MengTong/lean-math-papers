module

public import CasselsArithmetic.MixedPlane
public import CasselsArithmetic.MixedOrient

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Primes CasselsRelations.Frame
variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta
abbrev T (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] :=
  (Xcurve r D).twoTorsionCoeff (originX r D) (originY r D)
theorem Tnz (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] : T r D ≠ 0 :=
  twoTorsionCoeff_ne_zero _ _ _
theorem Pnz : globalLabel h hg ≠ 0 := by
  intro e
  exact (rad_data h hg).lift4_ne (by rw [← Twist.label_four h hg,e,map_zero])

theorem axis_point : (T r D).val =
    (Xcurve r D).pointCoeffEquiv (.some 0 0 marked_smooth) :=
  congrArg Subtype.val (origin_into r D)

theorem axes : globalLabel h hg ≠ T r D := by
  intro e
  have q := (congrArg Subtype.val e).trans (axis_point (r := r) (D := D))
  have w := (Xcurve r D).pointCoeffEquiv.injective q
  rw [pointAt, Point.some.injEq] at w
  exact (h.roots_ne hg).2 w.1

theorem acrossT : (rows h k hg).two (T r D) = T s D := by
  apply intoFour_inj
  change intoFour _ (restrictTwo (matchFour h k hg)
    ((Xcurve r D).twoTorsionCoeff _ _)) = _
  unfold T
  rw [restriction,origin_into,origin_into,matchMarked]

theorem acrossP : (rows h k hg).two (globalLabel h hg) = globalLabel k hg := by
  apply intoFour_inj
  change intoFour _ (restrictTwo (matchFour h k hg) _) = _
  rw [restriction,Twist.label_four h hg,Twist.label_four k hg,map_add,matchFirst]

theorem sum_axes : globalLabel h hg + globalLabel h (opposite_label hg) = T r D := by
  apply intoFour_inj
  rw [map_add,Twist.label_four h hg,Twist.label_four h (opposite_label hg),sum_marked h hg,T,origin_into]

theorem actionT (σ : G) : σ • T r D = T r D := by
  apply Subtype.ext
  rw [coe_smul_torsionCoeff,axis_point,smul_pointCoeffEquiv,Point.map_some]
  simp

theorem swap (σ : G) (e : σ g = -g) :
    σ • globalLabel h hg = T r D + globalLabel h hg := by
  rw [Twist.label_move,← sum_axes h hg,add_comm (globalLabel h hg),add_assoc,
    two_zero,add_zero]
  exact by simp [globalLabel,e]

theorem span_axes (x : (Xcurve r D).TorsionCoeff 2) :
    x = 0 ∨ x = T r D ∨ x = globalLabel h hg ∨ x = T r D + globalLabel h hg :=
  Twist.span_four ((Xcurve r D).natCard_torsionCoeff (two_unit ℚ)) (two_zero _)
    (Tnz _ _) (Pnz h hg) (axes h hg).symm x

include h hg in
theorem fixed_actions (σ : G) (e : σ g = g) (x : (Xcurve r D).TorsionCoeff 2) : σ • x = x := by
  have q := (label_stabilizer h hg σ).mpr e
  rcases span_axes h hg x with rfl|rfl|rfl|rfl <;> simp [smul_add,actionT,q]

theorem first_test (x : (Xcurve r D).TorsionCoeff 2) (σ : G) (e : σ g = -g) :
    test (Pnz h hg) (σ • x + x) = test (Tnz r D) x := by
  have p := swap h hg σ e
  have t := test_ne (Pnz h hg) (Tnz r D) (axes h hg).symm
  have j := test_ne (Tnz r D) (Pnz h hg) (axes h hg)
  have r₁ := (test_ker (Tnz r D) _).mpr (Or.inr rfl)
  have r₂ := (test_ker (Pnz h hg) _).mpr (Or.inr rfl)
  rcases span_axes h hg x with rfl|rfl|rfl|rfl <;>
    simp only [smul_add,p,actionT,smul_zero,map_zero,map_add,t,j,r₁,r₂] <;> decide

end Mixed
end
end CasselsRelations.Arith
