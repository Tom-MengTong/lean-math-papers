module

public import CasselsArithmetic.LocalTuple
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (I : Subgroup G)

/-- Cocycles vanishing on a subgroup, before quotienting by coboundaries. -/
def silentZ (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] (I : Subgroup G) :
    AddSubgroup (Z1 G M) where
  carrier := {c | ∀ g ∈ I, c.val g = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy g hg
    exact (congrArg₂ (· + ·) (hx g hg) (hy g hg)).trans (zero_add 0)
  neg_mem' := by
    intro x hx g hg
    exact neg_eq_zero.mpr (hx g hg)

def silentMap (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] (I : Subgroup G) :
    silentZ M I →+ H1 G M := (H1pi G M).comp (silentZ M I).subtype

omit [ContinuousSMul G M] in
theorem eval_injective (σ : G)
    (h : (Subgroup.closure (insert σ (I : Set G))).topologicalClosure = ⊤) :
    Function.Injective (fun c : silentZ M I => c.val.val σ) := by
  intro x y e
  refine Subtype.ext (Subtype.ext
    (eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top x.val.property y.val.property h ?_))
  intro g hg
  rcases hg with rfl|hg
  · exact e
  · exact (x.property g hg).trans (y.property g hg).symm

/-- If inertia acts trivially, all coboundaries vanish on inertia. -/
def silentDelta (h : ∀ g ∈ I, ∀ x : M, g • x = x) :
    M →+ silentZ M I :=
  AddMonoidHom.mk' (fun m => ⟨⟨d0 G M m, B1_le_Z1 G M (d0_mem_B1 m)⟩,
    fun g hg => (d0_apply m g).trans (sub_eq_zero.mpr (h g hg m))⟩)
      (fun m n => Subtype.ext (Subtype.ext (map_add _ m n)))

omit [IsTopologicalGroup G] in
theorem silent_ker (h : ∀ g ∈ I, ∀ x : M, g • x = x) :
    (silentMap M I).ker = (silentDelta I h).range := by
  ext x
  change (x.val : H1 G M) = 0 ↔ _
  rw [H1pi_eq_zero_iff,mem_B1_iff]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m,Subtype.ext (Subtype.ext (funext fun g => (d0_apply m g).trans (hm g)))⟩
  · rintro ⟨m,rfl⟩
    exact ⟨m,fun g => (d0_apply m g).symm⟩

omit [IsTopologicalGroup G] in
theorem mem_silentDelta_ker (h : ∀ g ∈ I, ∀ x : M, g • x = x) (m : M) :
    m ∈ (silentDelta I h).ker ↔ ∀ g : G, g • m = m := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro e g
    exact sub_eq_zero.mp ((d0_apply m g).symm.trans
      (congrArg (fun z : silentZ M I => z.val.val g) e))
  · exact fun e => Subtype.ext (Subtype.ext
      (funext fun g => (d0_apply m g).trans (sub_eq_zero.mpr (e g))))

/-- A single Frobenius value bounds the cocycles. The coboundaries cost
exactly the quotient by the global fixed points. -/
theorem frobenius_bound [Finite M] (σ : G)
    (h : (Subgroup.closure (insert σ (I : Set G))).topologicalClosure = ⊤)
    (u : ∀ g ∈ I, ∀ x : M, g • x = x) (J : AddSubgroup (H1 G M))
    (hj : J ≤ (silentMap M I).range)
    (hc : Nat.card (silentDelta I u).ker ≤ Nat.card J) :
    J = (silentMap M I).range := by
  have j := eval_injective (M := M) I σ h
  let _ : Finite (silentZ M I) := Finite.of_injective _ j
  let _ : Finite (silentMap M I).range :=
    Finite.of_surjective _ (silentMap M I).rangeRestrict_surjective
  apply AddSubgroup.eq_of_le_of_card_ge hj
  apply le_trans _ hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card (silentMap M I).ker from Nat.card_pos)
  rw [AddSubgroup.card_ker_mul_card_range, silent_ker I u,
    mul_comm, AddSubgroup.card_ker_mul_card_range]
  exact Nat.card_le_card_of_injective _ j

end
end CasselsRelations.Arith
