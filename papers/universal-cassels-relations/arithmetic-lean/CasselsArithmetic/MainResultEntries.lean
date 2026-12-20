module

public import CasselsArithmetic.AtlasKernel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MainResult
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Atlas Module LinearMap

variable {n r : ℕ}
def rectangle (n r : ℕ) : Mix n r →ₗ[F] Rectangle n r where
  toFun C i := C (unitVec i.1) (unitVec i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extended {U V : Type} [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] (L M : Submodule F U) (le : L ≤ M)
    (f : (M ⧸ L.comap M.subtype) →ₗ[F] V) :
    ∃ Z : U →ₗ[F] V, L ≤ ker Z ∧ ∀ x : M, Z x.val = f ((L.comap M.subtype).mkQ x) := by
  obtain ⟨Z,p⟩ := (f.comp (L.comap M.subtype).mkQ).exists_extend
  have eq (x : M) : Z x.val = f ((L.comap M.subtype).mkQ x) := DFunLike.congr_fun p x
  refine ⟨Z,?_,eq⟩
  intro u hu
  rw [mem_ker]
  simpa only [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr
    (show (⟨u,le hu⟩ : M) ∈ L.comap M.subtype from hu),map_zero] using eq ⟨u,le hu⟩

variable {V : Type} [AddCommGroup V] (m : V → V → F)
    (add : ∀ x y z, m (x+y) z = m x z + m y z)
    (sym : ∀ x y, m x y = m y x)
    (alt : ∀ x, m x x = 0)
    (A : Vec n →+ V) (B : Vec r →+ V)
include add sym
theorem from_rectangle (C : Mix n r)
    (e : ∀ i j, m (A (unitVec i)) (B (unitVec j)) = rectangle n r C (i,j)) :
    ∀ x y, m (A x) (B y) = C x y := by
  let d (x : Vec n) (y : Vec r) := m (A x) (B y) - C x y
  have z (x y) : d x y = 0 := by
    refine extend_point (fun v => d v y) (fun v w => ?_) (fun i => ?_) x
    · simp only [d,map_add,add,LinearMap.add_apply,add_sub_add_comm]
    refine extend_point (fun v => d (unitVec i) v) (fun v w => ?_)
      (fun j => sub_eq_zero.mpr (e i j)) y
    simp only [d,map_add,sym (A (unitVec i)),add,add_sub_add_comm]
  exact fun x y => sub_eq_zero.mp (z x y)

include alt in
theorem from_upper (C : Alt n) (e : ∀ (j : Fin n) (i : Fin j.val),
    m (A (unitVec (i.castLT (i.isLt.trans j.isLt)))) (A (unitVec j)) = entry n C ⟨j,i⟩) :
    ∀ x y, m (A x) (A y) = C.val x y := by
  apply from_rectangle m add sym A A C.val
  intro i j
  change _ = C.val (unitVec i) (unitVec j)
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact e j ⟨_,lt⟩
  · rw [alt,C.property _]
  have p : IsAlt C.val := C.property
  rw [sym,← p.neg,neg_eq_of_add_eq_zero_left (twice _)]
  exact e i ⟨_,gt⟩

end MainResult
end
end CasselsRelations.Arith
