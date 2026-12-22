import LCRescale

/-! A soluble cover with square norm belongs to the Kummer image
in the actual étale description, including all four boundary points. -/
open Polynomial WeierstrassCurve.Affine FourSelmer.Place.Cover
open scoped Classical
noncomputable section
namespace FourSelmer.Family
variable {K : Type*} [Field K] [CharZero K] {d P M a b c : K}

lemma of_sol (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : IsSquare (a*b*c))
    (s : Sol (2*d*P) (2*d*M) a b c) :
    letI := elliptic hd hp hm hs
    let W := (curve d P M).toAffine
    ∀ z : W.M, Writes W (2*d*P) (2*d*M) a b c z → z ∈ (μ (W:=W)).range := by
  intro W z e
  let _ : W.IsElliptic := elliptic hd hp hm hs
  have roots' := separated hd hp hm hs
  by_cases ht : s.t = 0
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := chart_zero ha hb hc h s ht
    have hz := e.compare (writes_one W _ _) roots' hi hj hk
    rw [hz]
    exact ⟨1,map_one _⟩
  obtain ⟨u,x,y,w,hx,hy,hw⟩ := chart_one s ht
  have he : Writes W (2*d*P) (2*d*M) (entry u (u+2*d*P) (u-2*d*M))
      (entry (u+2*d*P) u (u-2*d*M)) (entry (u-2*d*M) u (u+2*d*P)) (W.μX u) := by
    obtain ⟨v,hv,hv'⟩ := rep_class W u
    exact ⟨_,v,hv,hv',by simpa only [neg_mul] using three_entries d P M u hd hp hm hs⟩
  obtain ⟨i,hi⟩ := fill ha h hx hy hw
  obtain ⟨j,hj⟩ := fill hb (by rwa [mul_comm b a]) hy hx hw
  obtain ⟨k,hk⟩ := fill hc (by rwa [show c*a*b = a*b*c by ring]) hw hx hy
  have hz := e.compare he roots' hi hj hk
  obtain ⟨r,hr⟩ := h
  have hf : W.Nonsingular u (r*x*y*w) := by
    rw [←equation_iff_nonsingular, equation_iff, cubic]
    change (r*x*y*w)^2 + 0*u*(r*x*y*w) + 0*(r*x*y*w) = _
    rw [hy,hw,hx]
    linear_combination -x^2*y^2*w^2*hr
  refine ⟨Multiplicative.ofAdd (.some _ _ hf),?_⟩
  change W.μ₀ (.some _ _ hf) = z
  rw [μ₀_some,hz]

#print axioms of_sol
end FourSelmer.Family
