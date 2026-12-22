import NVBlock
import NTRanks

/-! Descent on the full torsion quotients at every neighbouring
pair of levels, not just at two and four. -/
noncomputable section
namespace FourSelmer.Pure
variable {R G H : Type} [AddCommGroup R] [AddCommGroup G] [AddCommGroup H]
    (k : R →+ H) (l : R →+ G) (p : G →+ H) (f : ∀ x, p (l x)=k x)

include f in
def descend : (G ⧸ image l) →+ (H ⧸ image k) :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp p) (by
    intro x h
    obtain ⟨t,v,rfl⟩ := AddSubgroup.mem_map.mp h
    rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,f,QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_map.mpr ⟨t,v,rfl⟩)

variable (i : H →+ G) (g : ∀ x, i (p x) = 2 • x)

include g in
lemma descend_kernel (x : G ⧸ image l) (z : descend k l p f x=0) :
    (2:ℕ) • x = 0 := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (image l) x
  have u : p w ∈ image k := (QuotientAddGroup.eq_zero_iff (p w)).mp z
  obtain ⟨t,h,e⟩ := AddSubgroup.mem_map.mp u
  rw [←map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,←g,←e,←f,g,←map_nsmul]
  exact AddSubgroup.mem_map.mpr ⟨_,(AddCommGroup.torsion R).nsmul_mem h 2,rfl⟩

include g f in
theorem decrease [Finite H] [Finite G] {n : ℕ} [NeZero n] (b : 1<n)
    (a : ∀ x : H, n • x=0) :
    width (n*2) (G ⧸ image l) ≤ width n (H ⧸ image k) := by
  have t := max_rank (G:=G ⧸ image l) (show 1 < n*2 by omega)
  exact (max_rank b).2 _ (step (descend k l p f) (quotient_exponent _ a)
    (descend_kernel k l p f i g) t.1)

#print axioms descend_kernel
#print axioms decrease
end FourSelmer.Pure
