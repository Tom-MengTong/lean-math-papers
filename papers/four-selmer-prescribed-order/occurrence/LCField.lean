import LCBase

/-! The split model and its descent polynomial over any field of
characteristic different from two, in particular a residue field. -/
open Polynomial WeierstrassCurve.Affine FourSelmer.Place.Cover
open scoped Classical
noncomputable section
namespace FourSelmer.Family.Residue
variable {K : Type*} [Field K] {d P M : K}

lemma smooth (h₂ : (2:K) ≠ 0) (hd : d ≠ 0) (hp : P ≠ 0)
    (hm : M ≠ 0) (hs : P+M ≠ 0) : (curve d P M).IsElliptic := by
  constructor
  rw [discriminant, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ h₂) (pow_ne_zero _ hd)) (pow_ne_zero _ hp))
    (pow_ne_zero _ hm)) (pow_ne_zero _ hs)

lemma split (h₂ : (2:K) ≠ 0) (hd : d ≠ 0) (hp : P ≠ 0)
    (hm : M ≠ 0) (hs : P+M ≠ 0) :
    Separated (curve d P M).toAffine (2*d*P) (2*d*M) := by
  have e := mul_ne_zero h₂ hd
  refine ⟨mul_ne_zero e hp,mul_ne_zero e hm,by rw [←mul_add]; exact mul_ne_zero e hs,?_⟩
  simp only [f, curve, map_neg,map_zero,map_mul,map_sub,map_ofNat,map_pow]
  ring

theorem residue_entries (h₂ : (2:K) ≠ 0) (d P M x : K) (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0)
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
  have h₁ : 2*d*P ≠ 0 := mul_ne_zero (mul_ne_zero h₂ hd) hp
  have hM : 2*d*M ≠ 0 := mul_ne_zero (mul_ne_zero h₂ hd) hm
  have h₃ : 2*d*(P+M) ≠ 0 := mul_ne_zero (mul_ne_zero h₂ hd) hs
  by_cases ha : x = 0
  · subst x
    simp [h₁, hM, fCofactor, curve]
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

lemma residue_sol (h₂ : (2:K) ≠ 0) (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    {a b c : K} :
    letI := smooth h₂ hd hp hm hs
    let W := (curve d P M).toAffine
    ∀ z : W.M, Writes W (2*d*P) (2*d*M) a b c z →
      z ∈ (μ (W:=W)).range → Nonempty (Sol (2*d*P) (2*d*M) a b c) := by
  intro W z e hz
  let _ : W.IsElliptic := smooth h₂ hd hp hm hs
  obtain ⟨x,hx⟩ := hz
  have h : W.μ₀ x.toAdd = z := hx
  rw [←h] at e
  obtain ⟨h0,h1,h2⟩ := roots d P M
  generalize x.toAdd = r at e
  cases r with
  | zero =>
    change Writes W _ _ a b c 1 at e
    obtain ⟨x,y,z,hx,hy,hz⟩ := e.squares (writes_one W _ _) h0 h1 h2
    exact ⟨infinity _ _ hx hy hz⟩
  | @some x y he =>
    rw [μ₀_some] at e
    have ht : Writes W (2*d*P) (2*d*M) (entry x (x+2*d*P) (x-2*d*M))
        (entry (x+2*d*P) x (x-2*d*M)) (entry (x-2*d*M) x (x+2*d*P)) (W.μX x) := by
      obtain ⟨u,hu,hu'⟩ := rep_class W x
      exact ⟨_,u,hu,hu',by simpa only [neg_mul] using residue_entries h₂ d P M x hd hp hm hs⟩
    obtain ⟨r,s,t,hr,hs,ht⟩ := e.squares ht h0 h1 h2
    obtain ⟨i,hi⟩ := unfill hr
    obtain ⟨j,hj⟩ := unfill hs
    obtain ⟨k,hk⟩ := unfill ht
    exact ⟨affine hi hj hk⟩

#print axioms residue_sol
end FourSelmer.Family.Residue
