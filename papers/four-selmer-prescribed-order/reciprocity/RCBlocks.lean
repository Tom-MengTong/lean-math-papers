import PairedBlocks

/-! Complete an arbitrary rectangular table and two alternating
restrictions to a single alternating form, including empty axes. -/
open FourSelmer.Flip FourSelmer.Reduction FourSelmer.Chart FourSelmer.Replace
noncomputable section
namespace FourSelmer.Pick
variable {a b : ℕ}

lemma complete_blocks (U : forms Bit (Bits (Fin a))) (V : forms Bit (Bits (Fin b)))
    (C : Fin a → Fin b → Bit) :
    ∃ B : Form a b, (∀ x y, B.val (x,0) (y,0) = U.val x y) ∧
      (∀ x y, B.val (0,x) (0,y) = V.val x y) ∧
      (∀ i j, B.val (Pi.basisFun Bit _ i,0) (0,Pi.basisFun Bit _ j) = C i j) := by
  let f := LinearMap.fst Bit (Bits (Fin a)) (Bits (Fin b))
  let g := LinearMap.snd Bit (Bits (Fin a)) (Bits (Fin b))
  let A := (Pi.basisFun Bit (Fin a)).constr Bit
    (fun i => (Pi.basisFun Bit (Fin b)).constr Bit (C i))
  let M := g.dualMap.comp (A.comp f)
  let B := LinearMap.BilinForm.comp U.val f f + LinearMap.BilinForm.comp V.val g g +
    (M + M.flip)
  have e (x y : Space a b) : B x y =
      U.val x.1 y.1 + V.val x.2 y.2 + (A x.1 y.2 + A y.1 x.2) := rfl
  have h : ∀ x, B x x = 0 := by
    intro x
    rw [e,U.property,V.property,zero_add,zero_add,twice]
  refine ⟨⟨B,h⟩,fun x y => ?_,fun x y => ?_,fun i j => ?_⟩
  · exact (e (x,0) (y,0)).trans (by simp)
  · exact (e (0,x) (0,y)).trans (by simp)
  · exact (e (Pi.basisFun Bit _ i,0) (0,Pi.basisFun Bit _ j)).trans
      (by simp only [map_zero,LinearMap.zero_apply,zero_add,add_zero,A,Module.Basis.constr_basis])

#print axioms complete_blocks
end FourSelmer.Pick
