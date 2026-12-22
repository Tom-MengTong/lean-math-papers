import XDNode

/-! At a twisting prime all three root distances have valuation one.
Once the second slot has trivial unit class after stripping U+V,
the two unit tests have a coordinate-free form. -/
namespace FourSelmer.Local
variable {p : ℕ} [Fact p.Prime] {a b c U V : ℚ_[p]}

noncomputable def stripped (x W : ℚ_[p]) := if x.valuation % 2 = 0 then x else x*W

lemma sq_same {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : IsSquare (x*y)) : IsSquare x ↔ IsSquare y :=
  ⟨fun s => sq_drop hx (by rw [mul_comm];exact h) s,fun s => sq_drop hy h s⟩

lemma remove_minus {x y : ℚ_[p]} (hm : IsSquare (-1:ℚ_[p]))
    (e : IsSquare (x * -y)) : IsSquare (x*y) := by
  simpa only [mul_neg,neg_one_mul,neg_neg] using hm.mul e

lemma from_strip (hb : b ≠ 0) (hn : IsSquare (a*b*c))
    (h : IsSquare (b*U)) : IsSquare (a*(c*U)) := by
  have e := sq_join hb (a:=a*c) (b:=U) (by rwa [mul_right_comm]) (by rwa [mul_comm])
  rwa [mul_assoc] at e

lemma Feasible.triple (h : Feasible U V a b c) (hp : p ≠ 2)
    (hm : IsSquare (-1:ℚ_[p])) (hu : U.valuation = 1)
    (hv : V.valuation = 1) (hw : (U+V).valuation = 1)
    (s : IsSquare (stripped b (U+V))) :
    (a.valuation % 2 ≠ b.valuation % 2 → IsSquare (U*(U+V))) ∧
    (IsSquare (stripped a (U+V)) ↔
      b.valuation % 2 = 0 ∨ IsSquare (V*(U+V))) := by
  have vn : V ≠ 0 := by rintro rfl;simp at hv
  have wn : U+V ≠ 0 := fun e => by rw [e] at hw;simp at hw
  have et := h.total
  by_cases i : a.valuation % 2 = 0
  · rw [stripped,ite_eq_left i]
    by_cases j : b.valuation % 2 = 0
    · rw [stripped,ite_eq_left j] at s
      have cc := (h.simple hp hu i).1 j
      have aa := sq_drop (mul_ne_zero h.hb h.hc) (by rw [←mul_assoc];exact h.norm) (s.mul cc)
      exact ⟨by omega,iff_of_true aa (.inl j)⟩
    rw [stripped,ite_eq_right j] at s
    have u := (h.simple hp hu i).2 (by omega)
    have cv := remove_minus hm ((h.ac.simple hp (by rw [neg_val,hv]) i).2 (by omega))
    have av := from_strip h.hb h.norm s
    have az := sq_link h.hc (a:=a*(U+V)) (by rwa [mul_right_comm,mul_assoc]) cv
    rw [mul_assoc,mul_comm (U+V)] at az
    exact ⟨fun _ => sq_link h.hb (by rwa [mul_comm]) s,by
      rw [or_iff_right j];exact sq_same h.ha (mul_ne_zero vn wn) az⟩
  rw [stripped,ite_eq_right i]
  by_cases j : b.valuation % 2 = 0
  · rw [stripped,ite_eq_left j] at s
    have au := remove_minus hm ((h.ba.simple hp (by rw [neg_val,hu]) j).2 (by omega))
    have cw := remove_minus hm ((h.bc.simple hp (by rw [neg_val,hw]) j).2 (by omega))
    have ac := sq_drop h.hb (by rw [mul_right_comm];exact h.norm) s
    have aw := sq_link h.hc ac cw
    exact ⟨fun _ => sq_link h.ha (by rwa [mul_comm]) aw,iff_of_true aw (.inl j)⟩
  have av := (h.ac.ba.simple hp (by rw [neg_neg,hv]) (by omega)).2 (by omega)
  rw [neg_neg] at av
  have aw : IsSquare (a*(U+V)*(V*(U+V))) := by
    convert av.mul (.sq (U+V)) using 1
    ring
  exact ⟨by omega,by
    rw [or_iff_right j];exact sq_same (mul_ne_zero h.ha wn) (mul_ne_zero vn wn) aw⟩

#print axioms Feasible.triple
end FourSelmer.Local
