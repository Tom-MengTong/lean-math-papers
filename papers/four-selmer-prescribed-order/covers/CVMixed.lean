import CVSite
/-! On the mixed cover the second tangent is x-z. Choose the sign
of x last. This also works at residue characteristic two. -/
noncomputable section
namespace FourSelmer.Place.Cover
variable {p A : ℕ} [Fact p.Prime] (a : Point A)

lemma mixed_available {R : ℚ} {x y z t : ℚ_[p]} (hA : A ≠ 0) (hR : R ≠ 0)
    (hs : y^2-A*z^2 = a.N*t^2) (hr : (A:ℚ_[p])*(x^2-z^2) = R*t^2)
    (nz : x = 0 → y = 0 → z = 0 → t = 0 → False) :
    Nonempty (MSite a R p) := by
  have ha : (A:ℚ_[p]) ≠ 0 := by exact_mod_cast hA
  have h1 : (a.N:ℚ_[p]) ≠ 0 := by exact_mod_cast a.N_ne
  have h2 : (R:ℚ_[p]) ≠ 0 := by exact_mod_cast hR
  have non : y ≠ 0 ∨ z ≠ 0 := by
    by_contra! h
    have ht : t = 0 := force h1 (by simpa [h.1,h.2] using hs.symm)
    have hx : x = 0 := force ha (by simpa [h.2,ht] using hr)
    exact nz hx h.1 h.2 ht
  obtain ⟨y',z',ey,ez,he⟩ := both ha h1 (cast_N a) hs non
  have hfirst : y'^2-A*z'^2 = a.N*t^2 := by rwa [ey,ez]
  by_cases hx : x = 0
  · refine ⟨⟨x,y',z',t,hfirst,by rwa [ez],he,sub_ne_zero.mpr ?_⟩⟩
    intro eq
    have hz : z = 0 := by simpa [←eq,hx] using ez.symm
    have ht : t = 0 := force h2 (by simpa [hx,hz] using hr.symm)
    have hy : y = 0 := by simpa [hz,ht] using hs
    exact nz hx hy hz ht
  · obtain ⟨x',ex,hx'⟩ := sign x z' hx
    exact ⟨⟨x',y',z',t,hfirst,by rwa [ex,ez],he,sub_ne_zero.mpr hx'⟩⟩

#print axioms mixed_available
end FourSelmer.Place.Cover
