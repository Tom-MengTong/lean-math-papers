import XDDigits
import XDNode

/-! Gap two at the dyadic place. It suffices that the third class
and the negative outer distance be squares. -/
namespace FourSelmer.Local
variable {a b c x y z U V : ℚ_[2]}

lemma Feasible.gap_dyadic (h : Feasible U V a b c)
    (hu : U.valuation = 1) (hw : (U+V).valuation = 2)
    (s : IsSquare (-(U+V))) (hs : IsSquare c) :
    IsSquare a ∨ IsSquare (a * -U) := by
  rcases h.chart with ⟨w,_,_⟩|⟨x,y,z,e,f,i,j,k⟩
  · exact .inl w
  have ez : z = y + -(U+V) := by rw [f,e];ring
  have ex : x = y + -U := by rw [e];ring
  have un : -U ≠ 0 := neg_ne_zero.mpr (by rintro rfl;simp at hu)
  have wn : -(U+V) ≠ 0 := neg_ne_zero.mpr (fun e => by simp [e] at hw)
  have vn := (neg_val U).trans hu
  have wm := (neg_val (U+V)).trans hw
  have ab := sq_drop h.hc h.norm hs
  by_cases low : y ≠ 0 ∧ y.valuation < 1
  · obtain ⟨yn,yl⟩ := low
    have l : y.valuation < 0 := by
      obtain ⟨xn,xe⟩ := dominant yn (fun _ => by omega) ex
      have xy := sq_link h.ha (a:=x) (by rwa [mul_comm]) ab
      have yx := sq_link h.hb (a:=x) xy j
      have g := square_digits yn xn un ex xe (by rwa [mul_comm])
      omega
    have cy := above yn (fun _ => by simp only [ite_true];omega) ez k
    have bc := sq_join yn j cy
    exact .inl (sq_drop (mul_ne_zero h.hb h.hc) (by rw [←mul_assoc];exact h.norm) bc)
  rw [add_comm] at ex ez
  refine .inr (above un ?_ ex i)
  intro yn
  have hy := mt (And.intro yn) low
  have ys := sq_val h.hb yn j
  have zs := sq_drop h.hc (by rw [mul_comm];exact k)
    hs (a:=z)
  have o := even_square zs
  have gy : 1 < y.valuation := by
    by_contra hn
    rw [add_comm] at ez
    have r := (dominant yn (fun _ => by omega) ez).2
    omega
  obtain ⟨xn,xe⟩ := dominant un (fun _ => by omega) ex
  have ge : 2 < y.valuation := by
    have := sq_val h.ha xn i
    have := even_square hs
    have := h.total
    omega
  obtain ⟨zn,ze⟩ := dominant wn (fun _ => by omega) ez
  have r := square_digits wn zn yn ez ze (s.mul zs)
  simp only [ite_true]
  omega

#print axioms Feasible.gap_dyadic
end FourSelmer.Local
