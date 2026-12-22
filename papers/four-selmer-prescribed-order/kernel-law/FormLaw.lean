import FormRestriction
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open LinearMap Module Matrix FourSelmer.Flip
noncomputable section
namespace FourSelmer.Reduction
variable {Y : Type} [AddCommGroup Y] [Module F Y] {r : ℕ} (b : Basis (Fin r) F Y)

lemma polar (V : forms F Y) (x y : Y) : V.val x y = V.val y x := by
  have h : V.val (x+y) (x+y) = 0 := V.property _
  rw [map_add V.val, LinearMap.add_apply, map_add, map_add, V.property x, V.property y, zero_add, add_zero] at h
  exact add_right_cancel (h.trans (twice _).symm)

lemma alt_iff (V : LinearMap.BilinForm F Y) :
    V ∈ forms F Y ↔ Alt (BilinForm.toMatrix b V) := by
  constructor
  · intro h
    refine ⟨?_, fun i => (BilinForm.toMatrix_apply b V i i).trans (h (b i))⟩
    ext i j
    rw [transpose_apply, BilinForm.toMatrix_apply, BilinForm.toMatrix_apply]
    exact polar ⟨V,h⟩ _ _
  · intro h x
    rw [BilinForm.apply_eq_dotProduct_toMatrix_mulVec b V x x]
    exact quad h _

def matrices : forms F Y ≃ Al r :=
  (BilinForm.toMatrix b).toEquiv.subtypeEquiv
    (p := fun V => V ∈ forms F Y) (q := Alt) (alt_iff b)

lemma kernel_matrix (V : forms F Y) :
    (ker V.val).map b.equivFun.toLinearMap = ker (matrices b V).val.mulVecLin := by
  ext x
  rw [Submodule.mem_map_equiv, mem_ker, mem_ker, mulVecLin_apply]
  change V.val (b.equivFun.symm x) = 0 ↔ (BilinForm.toMatrix b V.val) *ᵥ x = 0
  rw [← dotProduct_eq_zero_iff]
  simp_rw [fun w => dotProduct_comm ((BilinForm.toMatrix b V.val) *ᵥ x) w,
    BilinForm.dotProduct_toMatrix_mulVec, polar V _ (b.equivFun.symm x)]
  constructor
  · intro h w; rw [h]; rfl
  · intro h
    ext y
    simpa using h (b.equivFun y)

lemma kernel_dim (V : forms F Y) :
    finrank F (ker V.val) = nul (matrices b V).val :=
  (b.equivFun.ofSubmodules _ _ (kernel_matrix b V)).finrank_eq

include b in
theorem form_law (j : ℕ) :
    (Nat.card {V : forms F Y // finrank F (ker V.val) = j} : ℚ) / Nat.card (forms F Y) =
      law r j := by
  let e := (matrices b).subtypeEquiv (p := fun V => finrank F (ker V.val) = j)
    (q := fun A => nul A.val = j) (fun V => by rw [kernel_dim b])
  rw [Nat.card_congr e, Nat.card_congr (matrices b)]
  rfl

#print axioms form_law
end FourSelmer.Reduction
