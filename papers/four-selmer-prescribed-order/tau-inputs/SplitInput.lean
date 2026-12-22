import FamilyModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT

/-! Section 2. Exhibit a representative of the actual descent class. Evaluate
the SAME polynomial at all three roots, including at two-torsion. -/
open Polynomial WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace FourSelmer.Family
variable {K : Type*} [Field K]

def rep (W : WeierstrassCurve.Affine K) (x : K) : K[X] :=
  if W.f.eval x = 0 then C x - X + W.fCofactor x else C x - X

lemma rep_class (W : WeierstrassCurve.Affine K) [W.IsCharNeTwoNF] [W.IsElliptic] (x : K) :
    ∃ u : W.Aˣ, (u : W.A) = AdjoinRoot.mk W.f (rep W x) ∧ (u : W.M) = W.μX x := by
  by_cases h : W.f.eval x = 0
  · rw [rep, ite_eq_left h, μX_of_eval_f_eq_zero h]
    exact ⟨_, IsUnit.unit_spec _, rfl⟩
  · rw [rep, ite_eq_right h, μX_of_eval_f_ne_zero h]
    exact ⟨_, IsUnit.unit_spec _, rfl⟩

def entry (a b c : K) := if a = 0 then b*c else a

theorem three_entries [CharZero K] (d P M x : K) (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0)
    (hs : P+M ≠ 0) :
    let W := (curve d P M).toAffine
    let a := x
    let b := x + 2*d*P
    let c := x - 2*d*M
    ((rep W x).eval 0, (rep W x).eval (-2*d*P), (rep W x).eval (2*d*M)) =
      (entry a b c, entry b a c, entry c a b) := by
  have h : (curve d P M).toAffine.f.eval x = x * (x+2*d*P) * (x-2*d*M) :=
    (eval_f _ x).trans (cubic d P M x)
  dsimp only [rep, entry]
  rw [h]
  have h₁ : 2*d*P ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hd) hp
  have h₂ : 2*d*M ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hd) hm
  have h₃ : 2*d*(P+M) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hd) hs
  by_cases ha : x = 0
  · subst x
    simp [h₁, h₂, fCofactor, curve]
    ring_nf
    simp
  by_cases hb : x + 2*d*P = 0
  · have hc : x - 2*d*M ≠ 0 := fun hc => h₃ (by linear_combination hb - hc)
    simp only [ha, hb, hc, ite_true, ite_false, mul_zero, zero_mul, fCofactor, curve,
      eval_add, eval_sub, eval_C, eval_X, eval_pow, eval_mul, Prod.mk.injEq]
    rw [show x = -(2*d*P) by linear_combination hb]
    exact ⟨by ring, by ring, by ring⟩
  by_cases hc : x - 2*d*M = 0
  · simp only [ha, hb, hc, ite_true, ite_false, mul_zero, fCofactor, curve,
      eval_add, eval_sub, eval_C, eval_X, eval_pow, eval_mul, Prod.mk.injEq]
    rw [sub_eq_zero.mp hc]
    exact ⟨by ring, by ring, by ring⟩
  simp [ha, hb, hc]

#print axioms rep_class
#print axioms three_entries
theorem descent_triple [CharZero K] (d P M x : K) (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0)
    (hs : P+M ≠ 0) :
    letI := elliptic hd hp hm hs
    let W := (curve d P M).toAffine
    let a := x
    let b := x + 2*d*P
    let c := x - 2*d*M
    ∃ (p : K[X]) (u : W.Aˣ), (u : W.A) = AdjoinRoot.mk W.f p ∧ (u : W.M) = W.μX x ∧
      (p.eval 0, p.eval (-2*d*P), p.eval (2*d*M)) =
        (entry a b c, entry b a c, entry c a b) := by
  let _ := elliptic hd hp hm hs
  obtain ⟨u, hu, hc⟩ := rep_class (curve d P M).toAffine x
  exact ⟨_, u, hu, hc, three_entries d P M x hd hp hm hs⟩

#print axioms descent_triple
end FourSelmer.Family
