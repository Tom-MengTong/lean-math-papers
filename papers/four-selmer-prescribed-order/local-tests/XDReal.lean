import XDFeasible

/-! The coordinate belonging to the least root must be positive,
including when that coordinate vanishes on the affine chart. -/
namespace FourSelmer.Local
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c U V : K}

lemma Feasible.positive (h : Feasible U V a b c) (u : 0 < U) (w : 0 < U+V) :
    0 < b := by
  have ok : 0 < a*b*c := lt_of_le_of_ne h.norm.nonneg (mul_ne_zero (mul_ne_zero h.ha h.hb) h.hc).symm
  rcases h.chart with ⟨_,g,_⟩|⟨x,y,z,e,f,i,j,k⟩
  · exact lt_of_le_of_ne g.nonneg h.hb.symm
  by_contra! bad
  have hb := lt_of_le_of_ne bad h.hb
  have hy : y ≤ 0 := le_of_not_gt (fun m => (mul_neg_of_neg_of_pos hb m).not_ge j.nonneg)
  have hx : x < 0 := by linarith
  have hz : z < 0 := by linarith
  have ha : a < 0 := lt_of_le_of_ne
    (le_of_not_gt (fun m => (mul_neg_of_pos_of_neg m hx).not_ge i.nonneg)) h.ha
  have hc : c ≤ 0 := le_of_not_gt (fun m => (mul_neg_of_pos_of_neg m hz).not_ge k.nonneg)
  exact ok.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_pos_of_neg_of_neg ha hb).le hc)

lemma Feasible.positive_third (h : Feasible U V a b c) (v : V < 0) (w : U+V < 0) :
    0 < c := h.ac.positive (neg_pos.mpr v) (by linarith)

#print axioms Feasible.positive
#print axioms Feasible.positive_third
end FourSelmer.Local
