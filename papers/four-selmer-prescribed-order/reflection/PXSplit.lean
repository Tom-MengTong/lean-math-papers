import PXMorph

/-! Full rational two-torsion suffices for the parity calculation.
We will only need the assumption on four-isogenies when identifying
the first entry of the Smith path. -/
noncomputable section
open TauCeti CasselsRelations.Arith WeierstrassCurve WeierstrassCurve.Affine
open Classical FourSelmer.Twist
namespace FourSelmer.Signed
open Patch Plane

def Full (W : WeierstrassCurve ℚ) :=
  Nat.card {x : W.toAffine.Point | (2:ℕ) • x=0} = 4

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {e a b : ℚ} (r : Roots W e a b)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000

theorem twisted (h : Full W) (d : ℤ) : Full (family W d) :=
  (split_iff _).mp ((split_model W (Int.cast_ne_zero.mpr (part_ne d))).mpr
    ((split_iff W).mpr h))

def Roots.basis (h : Full W) : Flat W where
  a := r.line
  b := r.swap.line
  pa := W.twoTorsionCoeff_ne_zero r.point r.axis
  pb := W.twoTorsionCoeff_ne_zero r.swap.point r.swap.axis
  ne := by
    intro m
    have i := congrArg Subtype.val m
    rw [Roots.line,Roots.line,coe_twoTorsionCoeff,coe_twoTorsionCoeff] at i
    exact r.left (by simpa using (Point.some.inj (W.basePointCoeff_injective i)).1.symm)
  fixed := by
    intro σ x
    apply Subtype.ext
    rw [coe_smul_torsionCoeff]
    exact (split_iff W).mpr h _ (AddSubgroup.torsionBy.nsmul_iff.mp x.property) σ

theorem Roots.basis_aligned (h : Full W) : Aligned (r.basis h) r := ⟨rfl,rfl⟩

theorem choose_roots (h : Full W) :
    ∃ e a b, Roots (FourSelmer.Twist.model W (1:ℚ)) e a b ∧ 0 < a ∧ 0 < b := by
  have q := twisted h 0
  unfold Full at q
  rw [family,show Twist.part 0 = 1 by simp [Twist.part], Int.cast_one] at q
  exact root_exists rfl rfl q

#print axioms Roots.basis_aligned
#print axioms choose_roots
end FourSelmer.Signed
