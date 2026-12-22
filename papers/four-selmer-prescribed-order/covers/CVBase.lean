import CVPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.LocalCondition

/-! Transport one polynomial representative into the local cubic algebra,
then use the actual local Kummer condition to obtain a projective solution. -/
open Polynomial WeierstrassCurve.Affine FourSelmer.Place.Cover
open scoped Classical
noncomputable section
namespace FourSelmer.Family
variable {K : Type*} [Field K] {d P M U V a b c : K}

lemma Writes.base (L : Type*) [Field L] [Algebra K L]
    {W : WeierstrassCurve.Affine K} {m : W.M} (e : Writes W U V a b c m) :
    let f := algebraMap K L
    Writes (W.baseChange L).toAffine (f U) (f V) (f a) (f b) (f c) (W.localRes L m) := by
  obtain ⟨q,u,hu,rfl,hq⟩ := e
  refine ⟨q.map (algebraMap K L),Units.map (W.mapA L).toMonoidHom u,?_,rfl,?_⟩
  · change W.mapA L (u:W.A) = _
    rw [hu,mapA_mk]
  · simp only [Prod.mk.injEq] at hq
    rw [←hq.1,←hq.2.1,←hq.2.2,←eval_map_apply,←eval_map_apply,←eval_map_apply,
      map_zero,map_neg]

lemma model_local [CharZero K] (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF] (hw : W = curve d P M)
    {z : W.toAffine.M} (e : Writes W.toAffine (2*d*P) (2*d*M) a b c z)
    (h : z ∈ (μ (W:=W.toAffine)).range) :
    Nonempty (Sol (2*d*P) (2*d*M) a b c) := by
  subst W
  exact sol_of_point hd hp hm hs z e h

lemma local_sol [CharZero K] (L : Type*) [Field L] [CharZero L] [Algebra K L]
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0) :
    letI := elliptic hd hp hm hs
    let W := (curve d P M).toAffine
    let f := algebraMap K L
    ∀ z : W.M, Writes W (2*d*P) (2*d*M) a b c z → z ∈ W.localCondition L →
      Nonempty (Sol (f (2*d*P)) (f (2*d*M)) (f a) (f b) (f c)) := by
  intro W f z e hz
  let _ : W.IsElliptic := elliptic hd hp hm hs
  have e' := e.base L
  have hz' := (W.mem_localCondition_iff L).mp hz
  have hs' : f P+f M ≠ 0 := by rw [←map_add]; exact (map_ne_zero f).mpr hs
  have hw : W.baseChange L = curve (f d) (f P) (f M) := by
    simp [W,f,WeierstrassCurve.baseChange,WeierstrassCurve.map,curve,map_ofNat]
  simp only [map_mul,map_ofNat] at e' ⊢
  exact model_local ((map_ne_zero f).mpr hd) ((map_ne_zero f).mpr hp)
    ((map_ne_zero f).mpr hm) hs' _ hw e' hz'

#print axioms Writes.base
#print axioms local_sol
end FourSelmer.Family
