import MixedSite
/-! At odd inert places the tangent x-z is a unit after scaling if
the second right hand coefficient is a unit. Only integrality of
the first coefficient is required. -/
namespace FourSelmer.Place
noncomputable section
variable {p a B : ℕ} [Fact p.Prime] {x z : ℚ_[p]} {R : ℚ} {e : Point a}

lemma diff_unit (hz : ‖z‖ ≤ 1) (h : ‖x^2-z^2‖ = 1) : ‖x-z‖ = 1 := by
  have hx : ‖x‖ ≤ 1 := by
    have he : ‖x^2‖ ≤ 1 := by
      calc
        _ = ‖(x^2-z^2)+z^2‖ := by rw [sub_add_cancel]
        _ ≤ 1 := (Padic.nonarchimedean _ _).trans
          (max_le h.le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz))
    rw [norm_pow] at he
    nlinarith
  rw [sq_sub_sq,norm_mul] at h
  have hp : ‖x+z‖ ≤ 1 := (Padic.nonarchimedean _ _).trans (max_le hx hz)
  have hm : ‖x-z‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le hx (by rwa [norm_neg]))
  nlinarith [norm_nonneg (x-z)]

theorem MSite.inert (s : MSite e R p) (hp : p ≠ 2) (ns : ¬IsSquare (a:ZMod p))
    (hu : ¬p ∣ B) (hi : ‖(e.N:ℚ_[p])‖ ≤ 1) (hR : ‖(R:ℚ_[p])‖ = 1) :
    s.symbol B = 1 := by
  have ha : ¬p ∣ a := fun h => ns (by
    rw [(CharP.cast_eq_zero_iff _ p _).2 h]; exact IsSquare.zero)
  obtain ⟨w,ht,he⟩ := s.scaled (B:=B) (s.finite_of_inert ns)
    (by rintro rfl; exact hu (dvd_zero _))
  have hf : w.y^2 - a*w.z^2 = e.N := by simpa [ht] using w.first
  have hz : ‖w.z‖ ≤ 1 := by
    rw [←hf,inert_size ns] at hi
    have h := (le_max_right _ _).trans hi
    nlinarith
  have hu' : ‖w.x^2-w.z^2‖ = 1 := by
    have hs := congrArg norm w.second
    rw [ht,one_pow,mul_one,hR,norm_mul,outside_unit ha,one_mul] at hs
    exact hs
  have hb := outside_unit hu
  rw [←he,symbol,ht,inert_tangent e hp ns hb hf (by simpa [ht] using w.nz),
    atm_units hp (diff_unit hz hu') hb,one_mul]

#print axioms MSite.inert
end
end FourSelmer.Place
