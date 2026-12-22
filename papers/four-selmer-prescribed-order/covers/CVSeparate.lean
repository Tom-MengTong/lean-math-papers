import CVPoint
import Mathlib.Algebra.Polynomial.Roots

/-! Equality of the three values detects equality in the cubic algebra.
This is the inverse direction needed for multiplying named classes. -/
noncomputable section
open Polynomial WeierstrassCurve.Affine
namespace FourSelmer.Family
variable {K : Type*} [Field K] {d P M U V : K} {W : WeierstrassCurve.Affine K}

structure Separated (W : WeierstrassCurve.Affine K) (U V : K) : Prop where
  first : U ≠ 0
  second : V ≠ 0
  both : U+V ≠ 0
  factors : W.f = (X-C 0)*(X-C (-U))*(X-C V)

lemma separated [CharZero K] (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0) :
    Separated (curve d P M).toAffine (2*d*P) (2*d*M) := by
  have e := mul_ne_zero (by norm_num : (2:K) ≠ 0) hd
  refine ⟨mul_ne_zero e hp,mul_ne_zero e hm,by rw [←mul_add]; exact mul_ne_zero e hs,?_⟩
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ => (n:K)) Nat.cast_injective
  apply Polynomial.funext
  intro u
  rw [eval_f,cubic]
  simp

lemma Separated.equal (e : Separated W U V) {p q : K[X]}
    (h0 : p.eval 0 = q.eval 0) (h1 : p.eval (-U) = q.eval (-U)) (h2 : p.eval V = q.eval V) :
    AdjoinRoot.mk W.f p = AdjoinRoot.mk W.f q := by
  rw [AdjoinRoot.mk_eq_mk,e.factors]
  have h (x : K) (hx : p.eval x = q.eval x) : (p-q).eval x = 0 := by rw [eval_sub,hx,sub_self]
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show (p-q).IsRoot 0 from h 0 h0)
  have h' := h _ h1
  rw [hg,eval_mul,eval_sub,eval_X,eval_C,sub_zero] at h'
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr
    (show g.IsRoot (-U) from (mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr e.first))
  have h'' := h _ h2
  rw [hg,hr,eval_mul,eval_mul,eval_sub,eval_X,eval_C,sub_zero,eval_sub,eval_X,eval_C,
    sub_neg_eq_add,add_comm V U] at h''
  have hh : r.IsRoot V := (mul_eq_zero.mp ((mul_eq_zero.mp h'').resolve_left e.second)).resolve_left e.both
  obtain ⟨a,ha⟩ := dvd_iff_isRoot.mpr hh
  exact ⟨a,by rw [hg,hr,ha]; simp only [mul_assoc]⟩

lemma interpolate (hu : U ≠ 0) (hv : V ≠ 0) (h : U+V ≠ 0) (a b c : K) :
    ∃ z : K[X], z.eval 0 = a ∧ z.eval (-U) = b ∧ z.eval V = c := by
  refine ⟨C (a/(U*(-V))) * (X+C U) * (X-C V) +
    C (b/(U*(U+V))) * X * (X-C V) + C (c/(V*(U+V))) * X * (X+C U),?_,?_,?_⟩
  all_goals
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C]
    field_simp
    ring

#print axioms separated
#print axioms Separated.equal
#print axioms interpolate
end FourSelmer.Family
