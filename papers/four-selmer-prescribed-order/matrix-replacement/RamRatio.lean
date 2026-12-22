import RamClass

/-! At a ramified prime a norm of valuation one divided by -A already
has square unit class. This also supplies the local root for a tangent. -/
noncomputable section
namespace FourSelmer.Place
variable {p A : ℕ} [Fact p.Prime]

lemma ram_ratio (a : Point A) (hp : p ≠ 2) (ha : Squarefree A) (hd : p ∣ A)
    (h : ‖(a.N:ℚ_[p]) / A‖ = 1) :
    ∃ z : ℚ_[p], ‖z‖ = 1 ∧ (a.N:ℚ_[p]) = -(A:ℚ_[p])*z^2 := by
  let r : ℚ_[p] := -((a.N:ℚ_[p])/A)
  have hr : ‖r‖ = 1 := by unfold r; rw [norm_neg,h]
  have hn : (A:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne_zero
  have ex : (a.x:ℚ_[p])^2 = A*((a.y:ℚ_[p])^2-r) := by
    unfold r Point.N; push_cast; field_simp; ring
  obtain ⟨u,hu⟩ := integral (ram_bound_quot ha hd hr ex).le
  obtain ⟨v,hv⟩ := integral hr.le
  have hz : (PadicInt.toZMod u)^2 = PadicInt.toZMod v := by
    by_contra h'
    rw [← map_pow] at h'
    have hs := unit_sub h'
    rw [PadicInt.coe_pow,hu,hv] at hs
    exact ram_no_unit ha hd ex hs
  have hs : IsSquare r := by
    rw [←hv]
    exact local_square hp (unit_red (hv.symm ▸ hr)) ⟨_,by rw [← hz,sq]⟩
  obtain ⟨w,hw⟩ := hs
  rw [←sq] at hw
  refine ⟨w,?_,?_⟩
  · rw [hw,norm_pow] at hr
    nlinarith [norm_nonneg w]
  · rw [←hw]; unfold r; field_simp

theorem ram_value (a : Point A) (hp : p ≠ 2) (ha : Squarefree A) (hd : p ∣ A)
    (h : ‖(a.N:ℚ_[p]) / A‖ = 1) :
    ∃ v : ℚ_[p], 0^2 - A*v^2 = a.N * (1:ℚ_[p])^2 ∧ a.tangent 0 v 1 ≠ 0 ∧
      ∀ b : ℚ_[p], b ≠ 0 → H p (a.tangent 0 v 1) b = H p (A*2) b := by
  obtain ⟨z,hz,e⟩ := ram_ratio a hp ha hd h
  obtain ⟨w,hw,hw'⟩ := ram_tangent a hp ha hd hz e
  refine ⟨w,?_,hw'⟩
  rw [hw,e]; ring

#print axioms ram_value
end FourSelmer.Place
