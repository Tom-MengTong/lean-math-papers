import LCPoint
import CVBase

/-! The reverse implication in the local Kummer criterion.
The norm condition is essential in this direction. -/
open Polynomial WeierstrassCurve.Affine FourSelmer.Place.Cover
open scoped Classical
noncomputable section
namespace FourSelmer.Family
variable {K : Type*} [Field K] {d P M U V a b c : K}

lemma Separated.make {W : WeierstrassCurve.Affine K} (e : Separated W U V)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : ∃ z, Writes W U V a b c z := by
  obtain ⟨f,hf,hf',hf''⟩ := interpolate e.first e.second e.both a b c
  obtain ⟨g,hg,hg',hg''⟩ := interpolate e.first e.second e.both a⁻¹ b⁻¹ c⁻¹
  have hu : AdjoinRoot.mk W.f f * AdjoinRoot.mk W.f g = 1 := by
    rw [←map_mul,←map_one (AdjoinRoot.mk W.f)]
    apply e.equal <;> simp [hf,hf',hf'',hg,hg',hg'',ha,hb,hc]
  let u : W.Aˣ := ⟨_,_,hu,(mul_comm _ _).trans hu⟩
  exact ⟨u,f,u,rfl,rfl,by rw [hf,hf',hf'']⟩

lemma to_image [CharZero K] (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : IsSquare (a*b*c))
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF] (hw : W = curve d P M)
    {z : W.toAffine.M} (e : Writes W.toAffine (2*d*P) (2*d*M) a b c z)
    (s : Nonempty (Sol (2*d*P) (2*d*M) a b c)) : z ∈ (μ (W:=W.toAffine)).range := by
  subst W
  obtain ⟨r⟩ := s
  exact of_sol hd hp hm hs ha hb hc h r z e

lemma of_local_sol [CharZero K] (L : Type*) [Field L] [CharZero L] [Algebra K L]
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : IsSquare (a*b*c)) :
    letI := elliptic hd hp hm hs
    let W := (curve d P M).toAffine
    let f := algebraMap K L
    ∀ z : W.M, Writes W (2*d*P) (2*d*M) a b c z →
      Nonempty (Sol (f (2*d*P)) (f (2*d*M)) (f a) (f b) (f c)) → z ∈ W.localCondition L := by
  intro W f z e s
  let _ : W.IsElliptic := elliptic hd hp hm hs
  have e' := e.base L
  apply (W.mem_localCondition_iff L).mpr
  have hs' : f P+f M ≠ 0 := by rw [←map_add]; exact (map_ne_zero f).mpr hs
  have hw : W.baseChange L = curve (f d) (f P) (f M) := by
    simp [W,f,WeierstrassCurve.baseChange,WeierstrassCurve.map,curve,map_ofNat]
  have h' : IsSquare (f a*f b*f c) := by simpa only [map_mul] using h.map f
  simp only [map_mul,map_ofNat] at e' s
  exact to_image ((map_ne_zero f).mpr hd) ((map_ne_zero f).mpr hp)
    ((map_ne_zero f).mpr hm) hs' ((map_ne_zero f).mpr ha)
    ((map_ne_zero f).mpr hb) ((map_ne_zero f).mpr hc) h' _ hw e' s

#print axioms Separated.make
#print axioms of_local_sol
end FourSelmer.Family
