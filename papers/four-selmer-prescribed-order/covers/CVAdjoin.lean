import CVSeparate
/-! Product of representatives and the converse to Writes.squares.
The interpolating polynomial need not be assumed to be a unit. -/
noncomputable section
open Polynomial WeierstrassCurve.Affine
namespace FourSelmer.Family
variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {U V a b c a' b' c' : K} {m n : W.M}

theorem Writes.mul (h : Writes W U V a b c m) (h' : Writes W U V a' b' c' n) :
    Writes W U V (a*a') (b*b') (c*c') (m*n) := by
  obtain ⟨p,u,hu,rfl,he⟩ := h
  obtain ⟨q,v,hv,rfl,hf⟩ := h'
  refine ⟨p*q,u*v,by rw [map_mul,←hu,←hv]; rfl,rfl,?_⟩
  simp only [Prod.mk.injEq] at he hf
  simp only [eval_mul,he.1,he.2.1,he.2.2,hf.1,hf.2.1,hf.2.2]

lemma same_of_pow {u v : W.Aˣ} {z : W.A} (e : (v:W.A) = (u:W.A)*z^2) :
    (u : W.M) = (v : W.M) := by
  have h : IsUnit z := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (IsUnit.mul_iff.mp (e ▸ v.isUnit : IsUnit ((u:W.A)*z^2))).2
  have hv : v = u*h.unit^2 := Units.ext (by simpa only [Units.val_mul,Units.val_pow_eq_pow_val,
    IsUnit.unit_spec] using e)
  apply QuotientGroup.eq.mpr
  exact ⟨h.unit,show h.unit^2 = u⁻¹*v by rw [hv,inv_mul_cancel_left]⟩

lemma Writes.compare (h : Writes W U V a b c m) (h' : Writes W U V a' b' c' n)
    (e : Separated W U V) {x y z : K} (ha : a' = a*x^2) (hb : b' = b*y^2)
    (hc : c' = c*z^2) : m = n := by
  obtain ⟨p,u,hu,rfl,he⟩ := h
  obtain ⟨q,v,hv,rfl,hf⟩ := h'
  obtain ⟨r,hr,hr',hr''⟩ := interpolate e.first e.second e.both x y z
  apply same_of_pow (z:=AdjoinRoot.mk W.f r)
  rw [hu,hv,←map_pow,←map_mul]
  simp only [Prod.mk.injEq] at he hf
  apply e.equal
  · rw [hf.1,eval_mul,he.1,eval_pow,hr,ha]
  · rw [hf.2.1,eval_mul,he.2.1,eval_pow,hr',hb]
  · rw [hf.2.2,eval_mul,he.2.2,eval_pow,hr'',hc]

#print axioms Writes.mul
#print axioms Writes.compare
end FourSelmer.Family
