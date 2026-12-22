import CVRead
/-! A Kummer point gives a projective solution, including a point at
infinity or a point whose x-coordinate is a root of the cubic. -/
open Polynomial WeierstrassCurve.Affine FourSelmer.Place.Cover
open scoped Classical
noncomputable section
namespace FourSelmer.Family
variable {K : Type*} [Field K] [CharZero K] {d P M : K}

omit [CharZero K] in
lemma roots (d P M : K) :
    let W := (curve d P M).toAffine
    W.f.eval 0 = 0 ∧ W.f.eval (-(2*d*P)) = 0 ∧ W.f.eval (2*d*M) = 0 := by
  intro W
  have h (x : K) : W.f.eval x = x*(x+2*d*P)*(x-2*d*M) :=
    (eval_f _ x).trans (cubic d P M x)
  simp [h]

omit [CharZero K] in
lemma unfill {x y z a u : K} (h : entry x y z = a*u^2) : ∃ v : K, x = a*v^2 := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  · exact ⟨u,by simpa [entry,hx] using h⟩

lemma sol_of_point (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    {a b c : K} :
    letI := elliptic hd hp hm hs
    let W := (curve d P M).toAffine
    ∀ z : W.M, Writes W (2*d*P) (2*d*M) a b c z →
      z ∈ (μ (W:=W)).range → Nonempty (Sol (2*d*P) (2*d*M) a b c) := by
  intro W z e hz
  let _ : W.IsElliptic := elliptic hd hp hm hs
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
      exact ⟨_,u,hu,hu',by simpa only [neg_mul] using three_entries d P M x hd hp hm hs⟩
    obtain ⟨r,s,t,hr,hs,ht⟩ := e.squares ht h0 h1 h2
    obtain ⟨i,hi⟩ := unfill hr
    obtain ⟨j,hj⟩ := unfill hs
    obtain ⟨k,hk⟩ := unfill ht
    exact ⟨affine hi hj hk⟩

#print axioms sol_of_point
end FourSelmer.Family
