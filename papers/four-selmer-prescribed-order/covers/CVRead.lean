import SplitInput
import CVCover
/-! The three values come from one unit of the cubic algebra. In
particular the selected polynomial is shared by all three roots. -/
open Polynomial WeierstrassCurve.Affine
noncomputable section
namespace FourSelmer.Family
variable {K : Type*} [Field K] {U V a b c : K} {W : WeierstrassCurve.Affine K}

def Writes (W : WeierstrassCurve.Affine K) (U V a b c : K) (m : W.M) : Prop :=
  ∃ (p : K[X]) (u : W.Aˣ), (u : W.A) = AdjoinRoot.mk W.f p ∧ (u : W.M) = m ∧
    (p.eval 0,p.eval (-U),p.eval V) = (a,b,c)

lemma of_unit {u v : W.Aˣ} (hv : (u : W.M) = (v : W.M)) :
    ∃ z : W.A, (v:W.A) = (u:W.A)*z^2 := by
  obtain ⟨z,hz⟩ := QuotientGroup.eq.mp hv
  change z^2 = u⁻¹*v at hz
  have he : v = u*z^2 := by rw [hz,mul_inv_cancel_left]
  exact ⟨z,by rw [he]; simp⟩

lemma square_at {u v : W.Aˣ} {p q : K[X]}
    (hu : (u:W.A) = AdjoinRoot.mk W.f p)
    (hv : (v:W.A) = AdjoinRoot.mk W.f q)
    (he : (u : W.M) = (v : W.M)) {x : K} (hx : W.f.eval x = 0) :
    ∃ z : K, q.eval x = p.eval x*z^2 := by
  obtain ⟨z,hz⟩ := of_unit (W:=W) he
  let f := AdjoinRoot.lift (f:=W.f) (RingHom.id K) x (by rwa [eval₂_id])
  refine ⟨f z,?_⟩
  rw [hu,hv] at hz
  simpa only [f,map_mul,map_pow,AdjoinRoot.lift_mk,eval₂_id] using congrArg f hz

lemma writes_one (W : WeierstrassCurve.Affine K) (U V : K) : Writes W U V 1 1 1 1 :=
  ⟨1,1,by simp,by simp,by simp⟩

lemma Writes.squares {a' b' c' : K} {z : W.M} (h : Writes W U V a b c z)
    (h' : Writes W U V a' b' c' z) (h0 : W.f.eval 0 = 0)
    (h1 : W.f.eval (-U) = 0) (h2 : W.f.eval V = 0) :
    ∃ x y w : K, a' = a*x^2 ∧ b' = b*y^2 ∧ c' = c*w^2 := by
  obtain ⟨p,u,hp,hu,ha⟩ := h
  obtain ⟨q,v,hq,hv,hb⟩ := h'
  have he := hu.trans hv.symm
  obtain ⟨x,hx⟩ := square_at (W:=W) hp hq he h0
  obtain ⟨y,hy⟩ := square_at (W:=W) hp hq he h1
  obtain ⟨w,hw⟩ := square_at (W:=W) hp hq he h2
  simp only [Prod.mk.injEq] at ha hb
  exact ⟨x,y,w,by rw [←hb.1,←ha.1,hx],by rw [←hb.2.1,←ha.2.1,hy],
    by rw [←hb.2.2,←ha.2.2,hw]⟩

#print axioms Writes.squares
end FourSelmer.Family
