import LCRescale

/-! Necessity tests are applied to pairs of coordinates. Work in the
affine chart or the single squareclass at infinity. The value at a root
may vanish in the affine chart. -/
open FourSelmer.Place.Cover
noncomputable section
namespace FourSelmer.Local
variable {K : Type*} [Field K] {a b c x y z U V : K}

lemma sq_drop (hb : b ≠ 0) (h : IsSquare (a*b)) (s : IsSquare b) :
    IsSquare a := by
  simpa only [mul_div_cancel_right₀ _ hb] using h.div s

lemma sq_join (hx : x ≠ 0) (ha : IsSquare (a*x)) (hb : IsSquare (b*x)) :
    IsSquare (a*b) := by
  convert (ha.mul hb).div (.sq x) using 1
  field_simp

lemma sq_link (hx : x ≠ 0) (ha : IsSquare (a*x)) (hb : IsSquare (x*b)) :
    IsSquare (a*b) := sq_join hx ha (by rwa [mul_comm])

lemma sq_chain (hx : x ≠ 0) (hy : y ≠ 0) (ha : IsSquare (a*x)) (hb : IsSquare (b*y))
    (hs : IsSquare (y*x)) : IsSquare (a*b) :=
  sq_join hy (sq_join hx ha hs) hb

structure Feasible (U V a b c : K) : Prop where
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  norm : IsSquare (a*b*c)
  chart : (IsSquare a ∧ IsSquare b ∧ IsSquare c) ∨
    ∃ x y z : K, y = x+U ∧ z = x-V ∧ IsSquare (a*x) ∧ IsSquare (b*y) ∧ IsSquare (c*z)

lemma sq_pair (ha : x = a*y^2) : IsSquare (a*x) :=
  ⟨a*y,by rw [ha];ring⟩

theorem feasible_of_sol (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hn : IsSquare (a*b*c)) (s : Sol U V a b c) : Feasible U V a b c := by
  refine ⟨ha,hb,hc,hn,?_⟩
  by_cases ht : s.t = 0
  · obtain ⟨⟨_,i⟩,⟨_,j⟩,⟨_,k⟩⟩ := Family.chart_zero ha hb hc hn s ht
    left
    simpa only [mul_one] using And.intro (sq_pair i) (And.intro (sq_pair j) (sq_pair k))
  obtain ⟨x,_,_,_,i,j,k⟩ := Family.chart_one s ht
  exact .inr ⟨x,x+U,x-V,rfl,rfl,sq_pair i,sq_pair j,sq_pair k⟩

lemma Feasible.ac (h : Feasible U V a b c) : Feasible (-V) (-U) a c b := by
  refine ⟨h.ha,h.hc,h.hb,by rw [mul_right_comm];exact h.norm,?_⟩
  rcases h.chart with ⟨m,n,o⟩|⟨x,y,z,e,f,i,j,k⟩
  · exact .inl ⟨m,o,n⟩
  exact .inr ⟨x,z,y,by rw [f,sub_eq_add_neg],by rw [e,sub_neg_eq_add],i,k,j⟩

lemma Feasible.ba (h : Feasible U V a b c) : Feasible (-U) (U+V) b a c := by
  refine ⟨h.hb,h.ha,h.hc,by rw [mul_comm b];exact h.norm,?_⟩
  rcases h.chart with ⟨m,n,o⟩|⟨x,y,z,e,f,i,j,k⟩
  · exact .inl ⟨n,m,o⟩
  exact .inr ⟨y,x,z,by rw [e];ring,by rw [e,f];ring,j,i,k⟩

lemma Feasible.bc (h : Feasible U V a b c) : Feasible (-(U+V)) U b c a := by
  simpa only [neg_neg] using h.ba.ac

lemma Feasible.third (h : Feasible U V a b c) (s : IsSquare (a*b)) : IsSquare c :=
  sq_drop (mul_ne_zero h.ha h.hb) (by rw [mul_comm];exact h.norm) s

#print axioms feasible_of_sol
#print axioms Feasible.bc
end FourSelmer.Local
