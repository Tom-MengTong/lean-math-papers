import RawBlock
import MixedKernel

open LinearMap Module FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.Raw
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]
    (U : forms F X) (R : Y →ₗ[F] Dual F X) (V : forms F Y) (T : Y →ₗ[F] X)
    (ht : ∀ y ∈ K U R, U.val (T y) = R y)

abbrev reduced := ker (restrictForm (residual U R).flip (V + shift U T)).val

def proj (ht : ∀ y ∈ K U R, U.val (T y) = R y) (w : full U R V) :
    reduced U R V T := by
  have hy := (compatible U R w.val.2).mpr ⟨w.val.1,w.property.1⟩
  refine ⟨⟨w.val.2, hy⟩, (reduced_eq U R V T ht _).mpr ?_⟩
  have hd : w.val.1 - T w.val.2 ∈ ker U.val := by
    rw [mem_ker, map_sub, w.property.1, ht _ hy, sub_self]
  refine ⟨⟨_, hd⟩, ?_⟩
  change R.flip (w.val.1 - T w.val.2) = V.val w.val.2 - R.flip (T w.val.2)
  rw [map_sub, w.property.2]

include ht in
theorem raw_bijective (good : ∀ x, U.val x = 0 → R.flip x = 0 → x = 0) :
    Function.Bijective (proj U R V T ht) := by
  constructor
  · intro w z e
    have ey : w.val.2 = z.val.2 := congrArg (fun a => a.val.val) e
    apply Subtype.ext
    refine Prod.ext (sub_eq_zero.mp (good _ ?_ ?_)) ey
    · rw [map_sub, w.property.1, z.property.1, ey, sub_self]
    · rw [map_sub, w.property.2, z.property.2, ey, sub_self]
  · rintro ⟨y,hy⟩
    obtain ⟨s,hs⟩ := (reduced_eq U R V T ht y).mp hy
    change R.flip s.val = V.val y.val - R.flip (T y.val) at hs
    refine ⟨⟨(s.val + T y.val, y.val), ?_, ?_⟩, rfl⟩
    · change U.val (s.val + T y.val) = R y.val
      rw [map_add, show U.val s.val = 0 from s.property, ht _ y.property, zero_add]
    · change R.flip (s.val + T y.val) = V.val y.val
      rw [map_add, hs, sub_add_cancel]

#print axioms raw_bijective
end FourSelmer.Raw
