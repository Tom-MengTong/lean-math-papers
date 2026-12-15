module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
A block estimate via annihilators. The test space need not exhaust the new block.
No nonsingularity assumption on any diagonal block is needed.
-/
noncomputable section
open Module
namespace CasselsMoments

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] Module.Dual K V) (O T : Submodule K V)

/-- Radical of the restriction, as a subspace of the ambient space. -/
def oldRad : Submodule K V := O ⊓ O.dualAnnihilator.comap B

/-- Pair the old radical with the test space. Its kernel counts the survivors. -/
def cross : oldRad B O →ₗ[K] Module.Dual K T :=
  T.subtype.dualMap.comp (B.domRestrict (oldRad B O))

theorem mem_cross_ker (x : oldRad B O) :
    x ∈ LinearMap.ker (cross B O T) ↔ ∀ y : T, B x.val y.val = 0 := by
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

variable [FiniteDimensional K V]

/-- In dimensions, s ≤ z ≤ s+t, and z'+z ≤ r+2s. -/
theorem block_dimensions (alt : ∀ x, B x x = 0) :
    let z := finrank K (oldRad B O)
    let s := finrank K (LinearMap.ker (cross B O T))
    s ≤ z ∧ z ≤ s + finrank K T ∧
      finrank K (LinearMap.ker B) + z ≤
        (finrank K V - finrank K O) + 2 * s := by
  let R := oldRad B O
  let A := LinearMap.ker B
  let f := B.domRestrict R
  let S := LinearMap.ker (cross B O T)
  have hker : LinearMap.ker f ≤ S := by
    intro x hx
    apply (mem_cross_ker B O T x).mpr
    have h : B x.val = 0 := hx
    intro y
    rw [h]
    rfl
  have hcap : A ⊓ O ≤ S.map R.subtype := by
    intro x hx
    have h : B x = 0 := hx.1
    have hr : x ∈ R := ⟨hx.2, by change B x ∈ O.dualAnnihilator; rw [h]; exact zero_mem _⟩
    exact ⟨⟨x, hr⟩, hker (show B x = 0 from h), rfl⟩
  have hrange : LinearMap.range f ≤ (A ⊔ O).dualAnnihilator := by
    rintro _ ⟨x, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    obtain ⟨a, ha, o, ho, rfl⟩ := Submodule.mem_sup.mp hy
    have ha' : B a = 0 := ha
    have ho' : B x.val o = 0 :=
      (Submodule.mem_dualAnnihilator _).mp x.property.2 o ho
    have h := alt (x.val + a)
    rw [map_add B, LinearMap.add_apply, map_add, alt, ha', zero_add,
      LinearMap.zero_apply, add_zero] at h
    change B x.val (a + o) = 0
    rw [map_add, ho', add_zero, h]
  have h1 := Submodule.finrank_mono hker
  have h2 := (Submodule.finrank_mono hcap).trans (Submodule.finrank_map_le _ _)
  have h3 := Submodule.finrank_mono hrange
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊔ O)
  have h5 := A.finrank_sup_add_finrank_inf_eq O
  have h6 := f.finrank_range_add_finrank_ker
  have h7 := (cross B O T).finrank_range_add_finrank_ker
  have h8 := (LinearMap.range (cross B O T)).finrank_le
  rw [Subspace.dual_finrank_eq] at h8
  refine ⟨S.finrank_le, by omega, ?_⟩
  change finrank K A + finrank K R ≤ (finrank K V - finrank K O) + 2 * finrank K S
  dsimp only [S, f, R, A] at h1 h2 h3 h4 h5 h6 ⊢
  omega

/-- Numerical cardinality conversion for the binary spaces in the paper. -/
theorem card_binary (W : Type*) [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] : Fintype.card W = 2 ^ finrank (ZMod 2) W := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

end CasselsMoments
