import CVSign
import MixedSite
/-! Avoid both zeros on the same intersection of quadrics. -/
noncomputable section
namespace FourSelmer.Place.Cover
variable {K : Type*} [Field K] {s x : K}

lemma force (hs : s ≠ 0) (h : s*x^2 = 0) : x = 0 :=
  sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hs)

lemma conic_nonzero {A N L u v w t : K}
    (hA : A ≠ 0) (hN : N ≠ 0) (hs : u^2-A*v^2 = N*t^2)
    (hr : u^2-A*w^2 = L*t^2) (nz : u = 0 → v = 0 → w = 0 → t = 0 → False) :
    u ≠ 0 ∨ v ≠ 0 := by
  by_contra! h
  have ht : t = 0 := force hN (by simpa [h.1,h.2] using hs.symm)
  have hw : w = 0 := force hA (by simpa [h.1,ht] using hr)
  exact nz h.1 h.2 hw ht

lemma separate {A N L u v w t : K}
    (hne : N ≠ L) (hs : u^2-A*v^2 = N*t^2) (hr : u^2-A*w^2 = L*t^2)
    (nz : u = 0 → v = 0 → w = 0 → t = 0 → False) : v ≠ 0 ∨ w ≠ 0 := by
  by_contra! h
  have eq : N*t^2 = L*t^2 := by rw [←hs,←hr,h.1,h.2]
  have ht := force (sub_ne_zero.mpr hne) (show (N-L)*t^2 = 0 by rw [sub_mul,eq,sub_self])
  have hu : u = 0 := by simpa [h.1,ht] using hs
  exact nz hu h.1 h.2 ht

variable {p A : ℕ} [Fact p.Prime] (a c : Point A)

lemma cast_N :
    (a.x:ℚ_[p])^2 - A*(a.y:ℚ_[p])^2 = a.N := by unfold Point.N; push_cast; rfl

lemma available {u v w t : ℚ_[p]} (hA : A ≠ 0) (hne : a.N ≠ c.N)
    (hs : u^2-A*v^2 = a.N*t^2) (hr : u^2-A*w^2 = c.N*t^2)
    (nz : u = 0 → v = 0 → w = 0 → t = 0 → False) :
    Nonempty (Site a c p) := by
  have ha : (A:ℚ_[p]) ≠ 0 := by exact_mod_cast hA
  have h1 : (a.N:ℚ_[p]) ≠ 0 := by exact_mod_cast a.N_ne
  have h2 : (c.N:ℚ_[p]) ≠ 0 := by exact_mod_cast c.N_ne
  have hd : (a.N:ℚ_[p]) ≠ c.N := by exact_mod_cast hne
  rcases separate hd hs hr nz with hv|hw
  · have non := conic_nonzero ha h2 hr hs (fun e f g => nz e g f)
    obtain ⟨u',w',eu,ew,hc⟩ := both ha h2 (cast_N c) hr non
    have hl' : u'^2-A*v^2 = a.N*t^2 := by rwa [eu]
    obtain ⟨v',ev,hv'⟩ := second ha h1 (cast_N a) hl' hv
    exact ⟨⟨u',v',w',t,by rwa [ev],by rwa [eu,ew],hv',hc⟩⟩
  · obtain ⟨u',v',eu,ev,hv⟩ := both ha h1 (cast_N a) hs (conic_nonzero ha h1 hs hr nz)
    have hr' : u'^2-A*w^2 = c.N*t^2 := by rwa [eu]
    obtain ⟨w',ew,hw'⟩ := second ha h2 (cast_N c) hr' hw
    exact ⟨⟨u',v',w',t,by rwa [eu,ev],by rwa [ew],hv,hw'⟩⟩

#print axioms available
end FourSelmer.Place.Cover
