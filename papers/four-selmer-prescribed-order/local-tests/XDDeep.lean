import XDNode

/-! When the last two roots meet to depth at least four at 2, these
two first-coordinate classes suffice. No index theorem is used. -/
namespace FourSelmer.Local
variable {a b c x y z U V : ℚ_[2]}

theorem Feasible.deep (h : Feasible U V a b c)
    (hu : U.valuation = 1) (hw : 4 ≤ (U+V).valuation) :
    IsSquare a ∨ IsSquare (a * -U) := by
  rcases h.chart with ⟨w,_,_⟩|⟨x,y,z,e,f,i,j,k⟩
  · exact .inl w
  have ez : z = y + -(U+V) := by rw [f,e];ring
  have ex : x = -U + y := by rw [e];ring
  by_cases g : y ≠ 0 ∧ y.valuation ≤ 1
  · have u := above g.1 (U:=-(U+V)) (by rw [neg_val];simp;omega) ez k
    exact .inl (h.bc.third (sq_join g.1 j u))
  have un : -U ≠ 0 := neg_ne_zero.mpr (by rintro rfl;simp at hu)
  right
  apply above un _ ex i
  intro yn
  have ye := mt (And.intro yn) g
  obtain ⟨xn,xe⟩ := dominant un (fun _ => by rw [neg_val];omega) ex
  rw [neg_val] at xe ⊢
  simp only [ite_true]
  by_contra low
  obtain ⟨zn,ze⟩ := dominant yn (fun _ => by rw [neg_val];omega) ez
  have := sq_val h.ha xn i
  have := sq_val h.hb yn j
  have := sq_val h.hc zn k
  have := h.total
  omega

#print axioms Feasible.deep
end FourSelmer.Local
