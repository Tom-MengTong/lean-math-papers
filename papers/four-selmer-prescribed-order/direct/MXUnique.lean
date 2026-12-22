import LocalProducts
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-! No freedom in the alternating form once the three arithmetic
readings and the two position maps are specified. The argument also
covers an empty summand and never tests a forbidden diagonal. -/
open FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n r s h t p U : ℕ} {a : ReadingTable} {c : CrossTable}
  {m : List ℕ} {e : Fin r ↪o Fin (n+1)} {g : Fin s ↪o Fin (n+1)}
  {B C : Form r s}

theorem ProductsAt.unique
    (H : ProductsAt a c h t p U m ⟨r,s,e,g,B⟩)
    (K : ProductsAt a c h t p U m ⟨r,s,e,g,C⟩) : B = C := by
  apply Subtype.ext
  let w := Pi.basisFun Bit (Fin r)
  let y := Pi.basisFun Bit (Fin s)
  apply (w.prod y).ext
  intro i
  apply (w.prod y).ext
  intro j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases E : j = i
      · subst j
        exact (B.property _).trans (C.property _).symm
      simp only [Module.Basis.prod_apply,Sum.elim_inl,Function.comp_apply,
        LinearMap.inl_apply]
      have hz : w i j = 0 := by simp [w, Pi.basisFun_apply, Pi.single_eq_of_ne E]
      exact sgn_inj ((H.W (w i) j (w.ne_zero i) hz).trans
        (K.W (w i) j (w.ne_zero i) hz).symm)
    | inr j =>
      simp only [Module.Basis.prod_apply,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
        LinearMap.inl_apply,LinearMap.inr_apply]
      exact (H.WY i j).trans (K.WY i j).symm
  | inr i =>
    cases j with
    | inl j =>
      rw [Reduction.polar B,Reduction.polar C]
      simp only [Module.Basis.prod_apply,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
        LinearMap.inl_apply,LinearMap.inr_apply]
      exact (H.WY j i).trans (K.WY j i).symm
    | inr j =>
      by_cases E : j = i
      · subst j
        exact (B.property _).trans (C.property _).symm
      simp only [Module.Basis.prod_apply,Sum.elim_inr,Function.comp_apply,
        LinearMap.inr_apply]
      have hz : y i j = 0 := by simp [y, Pi.basisFun_apply, Pi.single_eq_of_ne E]
      exact sgn_inj ((H.Y (y i) j (y.ne_zero i) hz).trans
        (K.Y (y i) j (y.ne_zero i) hz).symm)

#print axioms ProductsAt.unique
end
end FourSelmer.Pick
