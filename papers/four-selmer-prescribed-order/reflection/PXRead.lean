import PXCover
import PXPlace
import PXBlocks

/-! Read the actual cohomology classes in the two local coordinates.
Membership in the local rows is exactly the Kummer condition on those places. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical Filter TauCeti
open FourSelmer.Flip
namespace FourSelmer.Signed
open Patch Plane
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] (D : Flat W) (ρ : Places)
  (P : Finset Nat.Primes)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

def locals := rows (U:=fun i : Site P => SC (spot i)) (fun i : Site P => localImage (chart D ρ (spot i)))

def read (x : Coh W 2) : Box P × Box P :=
  let f := fun i : Site P =>
    (chart D ρ (spot i)).read (W.torsionRes (ρ (spot i)) 2 x)
  (fun i => (f i).1, fun i => (f i).2)

theorem read_at (x : Coh W 2) (i : Site P) :
    (chart D ρ (spot i)).read (W.torsionRes (ρ (spot i)) 2 x) =
    ((read D ρ P x).1 i,(read D ρ P x).2 i) := rfl

theorem read_vec (x : Coh W 2) (a b : ℚˣ)
    (u : D.extract D.a x = value a) (v : D.extract D.b x = value b) :
    read D ρ P x = (vec P a,vec P b) := by
  apply Prod.ext
  · exact funext (fun i => class_commutes (ρ (spot i)) D D.pa x a u)
  exact funext (fun i => class_commutes (ρ (spot i)) D D.pb x b v)

theorem in_locals (x : Coh W 2) : read D ρ P x ∈ locals D ρ P ↔
    ∀ i : Site P, W.torsionRes (ρ (spot i)) 2 x ∈ (ordMap W (Loc (spot i))).range := by
  constructor
  · intro h i
    have hi := h i
    rw [← read_at] at hi
    obtain ⟨w,hw⟩ := hi
    exact ⟨w,(chart D ρ (spot i)).read.injective hw⟩
  intro g i
  obtain ⟨w,hw⟩ := g i
  exact ⟨w,(congrArg (chart D ρ (spot i)).read hw).trans (read_at D ρ P x i)⟩

variable {D ρ P}
local notation "A" => W.selmerGroup (L:=Loc) ρ 2
theorem Covers.mem (h : Covers D ρ P) (x : A) :
    read D ρ P x.val ∈ meet (U:=Box P) (diag P) (locals D ρ P) := by
  have s := (W.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L:=Loc)
    ρ (two_unit ℚ)).mp x.property
  refine ⟨(in_locals D ρ P _).mpr (fun i => s (spot i)),?_⟩
  obtain ⟨a,b,t,u,v,w⟩ := h.2.2 x
  rw [read_vec D ρ P _ a b v w]
  exact ⟨mem_diag.mpr ⟨a,t,rfl⟩,mem_diag.mpr ⟨b,u,rfl⟩⟩

theorem Covers.inj (h : Covers D ρ P) {x y : A}
    (t : read D ρ P x.val = read D ρ P y.val) : x = y := by
  apply sub_eq_zero.mp
  apply h.1
  intro p i
  let j : Site P := some ⟨p,i⟩
  have e := congrArg (fun z : Box P × Box P => (z.1 j,z.2 j)) t
  have q : W.torsionRes (ρ (spot j)) 2 x.val = W.torsionRes (ρ (spot j)) 2 y.val :=
    (chart D ρ (spot j)).read.injective e
  change W.torsionRes (ρ (spot j)) 2 (x.val - y.val) = 0
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr q)

#print axioms Covers.mem
#print axioms Covers.inj
end FourSelmer.Signed
