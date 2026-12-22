import PXBlocks
import PXSmall
import PXProjection
import PXArithmetic
import ZTArea

/-! The local image has exactly half the dimension of the ambient
space. The lower bound uses the local Kummer index, including the
index at 2. The reverse inequality uses the norm identity. -/
noncomputable section
open Module LinearMap TauCeti CasselsRelations.Arith WeierstrassCurve
open FourSelmer.Flip
namespace FourSelmer.Signed
open Patch Plane Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

def locDual (v : CasselsRelations.Arith.Place) (x : SC v) : SC v →ₗ[F] F :=
  (AddMonoidHom.mk' (pairBit x) (by
    intro y z
    rw [pair_comm,add_at v,pair_comm y,pair_comm z])).toZModLinearMap 2

def locForm (v : CasselsRelations.Arith.Place) : LinearMap.BilinForm F (SC v) :=
  (AddMonoidHom.mk' (locDual v) (by
    intro x y
    exact LinearMap.ext (fun z => add_at v x y z))).toZModLinearMap 2

theorem loc_non (v : CasselsRelations.Arith.Place) : (locForm v).Nondegenerate :=
  ⟨fun x h => sep_at v x h,fun y h => sep_at v y (fun x => (pair_comm y x).trans (h x))⟩

theorem odd_dim (p : Nat.Primes) (o : p.val ≠ 2) : finrank F (SC (fp p)) = 2 :=
  GroupType.degree (by rw [pad_count,ite_eq_right o]; rfl)

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] (D : Flat W) (ρ : Places)
  (v : CasselsRelations.Arith.Place)

abbrev chart := base (ρ v) D
abbrev source := (ordMap W (Loc v)).range

include D in
theorem slot_size : Nat.card (Slot W v) ≤ Nat.card (SC v) := by
  cases v with
  | real => exact (at_real D).2.trans_eq real_count.symm
  | finite p hp => exact (at_finite D ⟨p,hp⟩).2.trans_eq (pad_count _).symm

theorem loc_card :
    Nat.card (localImage (chart D ρ v)) = Nat.card (source (W:=W) v) := by
  let d := chart D ρ v
  let f := (ordMap W (Loc v))
  let g := d.read.toAddMonoidHom.comp f
  change Nat.card g.range = Nat.card f.range
  rw [← AddSubgroup.index_ker,← AddSubgroup.index_ker]
  have e : g.ker = f.ker := by
    ext x
    rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
    exact d.read.map_eq_zero_iff
  rw [e]

theorem loc_lower :
    finrank F (SC v) ≤ finrank F (localImage (chart D ρ v)) := by
  have s : Nat.card (Slot W v) * Nat.card (source (W:=W) v) =
      Nat.card (SC v) * Nat.card (SC v) := by
    rw [← pow_two,←(chart D ρ v).card]
    exact (source (W:=W) v).index_mul_card
  have h : Nat.card (SC v) ≤ Nat.card (localImage (chart D ρ v)) := by
    rw [loc_card]
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=SC v))
    exact s.ge.trans (Nat.mul_le_mul_right _ (slot_size D v))
  rw [count_exp (SC v),count_exp ↥(localImage (chart D ρ v))] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem loc_dimension {e a b : Loc v} {r : Roots (W⁄(Loc v)) e a b}
    (k : Aligned (chart D ρ v) r) :
    finrank F (localImage (chart D ρ v)) = finrank F (SC v) := by
  let c := Units.mk0 (b-a) (sub_ne_zero.mpr (Ne.symm r.diff))
  exact dimension (loc_non v) (loc_lower D ρ v)
    (c:=value c) (k.quadratic (add_at v) c rfl)

#print axioms loc_dimension
end FourSelmer.Signed
