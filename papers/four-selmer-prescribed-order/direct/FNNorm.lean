import CVCombine
import CVNonzero

/-! The norm equation for one triple is a theorem, rather than a
side condition on its three entries. -/
open Polynomial WeierstrassCurve.Affine
noncomputable section
open scoped Classical
namespace FourSelmer.Family
variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} {U V a b c : K} {z : W.M}

theorem triple_exists (W : WeierstrassCurve.Affine K) (U V : K) (z : W.M) :
    ∃ a b c, Writes W U V a b c z := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (G:=W.Aˣ) _ z
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (g:=W.f) (u:W.A)
  exact ⟨_,_,_,p,u,hp.symm,rfl,rfl⟩

lemma Separated.norm_eq (e : Separated W U V) (p : K[X]) :
    Algebra.norm K (AdjoinRoot.mk W.f p) = p.eval 0 * p.eval (-U) * p.eval V := by
  let f : Fin 3 → K := ![0,-U,V]
  have hf : W.f = ∏ i, (X-C (f i)) := by
    rw [Fin.prod_univ_three]
    exact e.factors
  rw [AdjoinRoot.norm_mk_eq_prod_eval hf,Fin.prod_univ_three]
  rfl

lemma Writes.norm (e : Separated W U V) (h : Writes W U V a b c z) :
    (W.normM z = 1 ↔ IsSquare (a*b*c)) ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  obtain ⟨p,u,hp,rfl,hq⟩ := h
  simp only [Prod.mk.injEq] at hq
  have hn : Algebra.norm K (u:W.A) = a*b*c := by rw [hp,e.norm_eq,hq.1,hq.2.1,hq.2.2]
  have hz : a*b*c ≠ 0 := hn ▸ (u.isUnit.map (Algebra.norm K)).ne_zero
  have hx := mul_ne_zero_iff.mp hz
  refine ⟨?_,(mul_ne_zero_iff.mp hx.1).1,(mul_ne_zero_iff.mp hx.1).2,hx.2⟩
  rw [normM_mk,TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,by rw [←hn,←sq]; exact hx.symm⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,by rw [sq]; exact hx.symm.trans hn.symm⟩

#print axioms triple_exists
#print axioms Writes.norm
end FourSelmer.Family
