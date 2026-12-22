import NBActual

/-! The cyclic factors in the kernel description after Smith II,
Definition 2.10, already detect all continuous cohomology classes
in degree one for the split two-torsion module. -/
open TauCeti TauCeti.ContCohomology WeierstrassCurve FourSelmer.Twist
noncomputable section
namespace FourSelmer.Favored

section
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M]

theorem detect (triv : ∀ (σ : G) (x : M), σ • x = x)
    (J : G → Subgroup G) (j : ∀ σ, σ ∈ J σ) (a : H1 G M)
    (h : ∀ σ, explicitRes1 G M (J σ) a = 0) : a = 0 := by
  obtain ⟨z,rfl⟩ := (QuotientAddGroup.mk_surjective a)
  refine H1pi_eq_zero_iff.mpr (mem_B1_iff.mpr ⟨0,fun σ => ?_⟩)
  rw [smul_zero,sub_self]
  have e := h σ
  rw [explicitRes1_mk] at e
  obtain ⟨x,k⟩ := mem_B1_iff.mp (H1pi_eq_zero_iff.mp e)
  have y : σ • x - x = z.val σ := k ⟨σ,j σ⟩
  rw [triv,sub_self] at y
  exact y

end

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

theorem trivial (h : Good W) (σ : AbsoluteGaloisGroup ℚ) (x : W.TorsionCoeff 2) :
    σ • x = x := by
  apply Subtype.ext
  rw [coe_smul_torsionCoeff]
  exact (split_iff W).mpr h.full _ (AddSubgroup.torsionBy.nsmul_iff.mp x.property) σ

def closed (σ : AbsoluteGaloisGroup ℚ) := (Subgroup.zpowers σ).topologicalClosure

lemma mem_closed (σ : AbsoluteGaloisGroup ℚ) : σ ∈ closed σ :=
  (Subgroup.zpowers σ).le_topologicalClosure (Subgroup.mem_zpowers σ)

theorem universal (h : Good W) (a : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 2))
    (e : ∀ σ, explicitRes1 _ _ (closed σ) a = 0) : a = 0 :=
  detect (trivial W h) closed mem_closed a e

#print axioms universal
end FourSelmer.Favored
