module

public import CasselsArithmetic.FlexibleEvery
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Balance
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000

open LinearMap Module

/-- A basis for the solutions of the homogeneous equations, with
the dimension specified in advance. -/
theorem present (M : Matrix J J F) {n : ℕ}
    (e : finrank F (ker M.mulVecLin) = n) :
    ∃ b : Vec n →ₗ[F] (J → F), Function.Injective b ∧
      ∀ w, (∀ i, (∑ j, M i j * w j) = 0) ↔ ∃ x, b x = w := by
  have d : finrank F (Vec n) = finrank F (ker M.mulVecLin) := by
    simp only [e,Vec,finrank_pi,Fintype.card_fin]
  let p := LinearEquiv.ofFinrankEq (R := F) _ _ d
  refine ⟨(ker M.mulVecLin).subtype.comp p.toLinearMap,Subtype.val_injective.comp p.injective,?_⟩
  intro w
  change (∀ i, (M.mulVecLin w) i = 0) ↔ ∃ x, (p x).val = w
  constructor
  · intro hw
    obtain ⟨x,hx⟩ := p.surjective ⟨w,mem_ker.mpr (funext hw)⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  rintro ⟨x,rfl⟩ i
  exact congrFun (mem_ker.mp (p x).property) i

include s in
/-- The two normalized systems have the same dimension for any
admissible twist. There is no alignment hypothesis here. -/
theorem pair_bases :
    ∃ (n : ℕ) (k b : Vec n →ₗ[F] (J → F)), Function.Injective k ∧ Function.Injective b ∧
      (∀ w, passes D q w (dot (eps ∘ q) w) 1 ↔ ∃ x, k x = w) ∧
      (∀ w, passes D q w 0 0 ↔ ∃ x, b x = w) := by
  let M := readMatrix q l D
  let n := finrank F (ker M.mulVecLin)
  have equal : finrank F (ker M.transpose.mulVecLin) = n := by
    have x := M.mulVecLin.finrank_range_add_finrank_ker
    have y := M.transpose.mulVecLin.finrank_range_add_finrank_ker
    have z := M.rank_transpose
    unfold Matrix.rank at z
    unfold n
    omega
  obtain ⟨k,i,hk⟩ := present _ equal
  obtain ⟨b,j,hb⟩ := present M (n:=n) rfl
  refine ⟨n,k,b,i,j,fun w => ?_,fun w => ?_⟩
  · rw [s.sp.source_passes,← col_zeros]
    exact hk w
  rw [s.sp.target_passes,← row_zeros]
  exact hb w

end Balance
end
end CasselsRelations.Arith
