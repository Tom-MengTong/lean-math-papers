import CVPoint
import CVAdjoin

/-! Recover the missing coordinate at a root and handle solutions
with t = 0. These steps are field identities, with no local choices. -/
open Polynomial WeierstrassCurve.Affine FourSelmer.Place.Cover
noncomputable section
namespace FourSelmer.Family
variable {K : Type*} [Field K] {a b c u v w U V x y z : K}

lemma opposite_square (ha : a ≠ 0) (h : IsSquare (a*b*c))
    (hv : v = b*y^2) (hw : w = c*z^2) : ∃ j, v*w = a*j^2 := by
  obtain ⟨s,hs⟩ := h
  refine ⟨s*y*z/a,?_⟩
  rw [hv,hw]
  field_simp
  linear_combination y^2*z^2*hs

open scoped Classical in
lemma fill (ha : a ≠ 0) (h : IsSquare (a*b*c))
    (hu : u = a*x^2) (hv : v = b*y^2) (hw : w = c*z^2) :
    ∃ j, entry u v w = a*j^2 := by
  unfold entry
  split
  · exact opposite_square ha h hv hw
  · exact ⟨x,hu⟩

lemma at_pole (ha : a ≠ 0) (h : IsSquare (a*b*c))
    (hu : u ≠ 0) (hv : u = b*y^2) (hw : u = c*z^2) : ∃ j, 1 = a*j^2 := by
  obtain ⟨r,hr⟩ := opposite_square ha h hv hw
  exact ⟨r/u,by field_simp; linear_combination hr⟩

lemma chart_zero (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : IsSquare (a*b*c)) (s : Sol U V a b c) (ht : s.t = 0) :
    (∃ x, 1 = a*x^2) ∧ (∃ y, 1 = b*y^2) ∧ (∃ z, 1 = c*z^2) := by
  have hy : a*s.x^2 = b*s.y^2 := by symm; simpa [ht,sub_eq_zero] using s.left
  have hz : a*s.x^2 = c*s.z^2 := by simpa [ht,sub_eq_zero] using s.right
  have hu : a*s.x^2 ≠ 0 := by
    intro e
    exact s.proper (by simpa [ha] using e)
      (by simpa [hb] using hy.symm.trans e) (by simpa [hc] using hz.symm.trans e) ht
  exact ⟨at_pole ha h hu hy hz,
    at_pole hb (by rwa [mul_comm b a]) hu (y:=s.x) rfl hz,
    at_pole hc (by rwa [show c*a*b = a*b*c by ring]) hu (y:=s.x) rfl hy⟩

lemma chart_one (s : Sol U V a b c) (ht : s.t ≠ 0) :
    ∃ u x y z, u = a*x^2 ∧ u+U = b*y^2 ∧ u-V = c*z^2 := by
  refine ⟨a*(s.x/s.t)^2,s.x/s.t,s.y/s.t,s.z/s.t,rfl,?_,?_⟩
  · field_simp
    linear_combination -s.left
  · field_simp
    linear_combination s.right

#print axioms fill
#print axioms chart_zero
#print axioms chart_one
end FourSelmer.Family
