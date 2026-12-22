import RowSolutions

/-! The remaining integer count is a statement about four-variable
integral quadrics with a common weight at each radius. It does not
mention any curve, row selection or moving symbol. -/
open Finset Real FourSelmer.Replace FourSelmer.Short FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {n h j : ℕ} {X F : ℝ} {Q : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {l k : ℤ} {g : Gate Q l k} {T V : ℕ → ℕ → ℂ}
  {b : Rows w g (fun p q => T p q * V p q) (F*X)}

def innerPair (P : ℕ) (x : ℤ × ℤ) := |x.1| ≤ (P:ℤ) ∧ |x.2| ≤ (P:ℤ)

def Quad.Estimate (F : ℝ) : Prop :=
  ∀ P : ℕ, 2 ≤ P → ∃ (K : ℝ) (W : Pt → ℝ), 0 ≤ K ∧ K ≤ F ∧
    (∀ x, 0 ≤ W x) ∧ (∀ x, innerPair P x.1 → innerPair P x.2 → 1 ≤ W x) ∧
    ∀ G : Quad, G.P = P → G.Size → G.Common W K

theorem Range.innerPair {A U : ℕ} {d : Local A U}
    (r : Range X F h j) (u : Primitive d) (ha : (A:ℝ) ≤ cap h 160)
    (hu : (U:ℝ) ≤ F*X) : innerPair (wide X F h) (u.x,u.y) := by
  obtain ⟨hx,hy⟩ := r.point u ha hu
  exact ⟨(abs_lt.mpr hx).le,(abs_lt.mpr hy).le.trans (Int.ofNat_le.mpr r.larger)⟩

theorem RowArithmetic.dual (u : RowArithmetic b) (r : Range X F h j)
    (C : Quad.Estimate F) (a : LeftRows b) (a' : RightRows b)
    (hT : a.toBranch.realizes T) (hV : a'.realizes V)
    (e : Column y) : Nonempty (BothPoints T V b e X) := by
  obtain ⟨K,W,hp,hm,h0,h1,H⟩ := C (wide X F h) r.base
  let z := onSet w.S fun p hp => (left a p hp).z
  let z' := onSet w.S fun p hp => (right a' e p hp).z
  let pt0 := fun p (hp : p ∈ w.S) =>
    (((left a p hp).x,(left a p hp).y),((right a' e p hp).x,(right a' e p hp).y))
  let pt := onSet w.S pt0
  have hz (p : ℕ) (hp : p ∈ w.S) : z p = (left a p hp).z := onSet_eq _ _ hp
  have hz' (p : ℕ) (hp : p ∈ w.S) : z' p = (right a' e p hp).z := onSet_eq _ _ hp
  have hx (p : ℕ) (hp : p ∈ w.S) : pt p = pt0 p hp := onSet_eq _ _ hp
  have ht : K ≤ cap h 1 := by linarith [r.tiny,r.hf]
  refine ⟨⟨a.A,a'.A,a.bound,a'.bound,a.r,a'.r,u.hl,u.fresh,wide X F h,coefficient h,K,hp,
    ht,W,z,z',pt,par a' e,?_,?_,?_,?_,par_bound a' r.hh e,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p hi; rw [hz p hi]; exact (left a p hi).pos
  · intro p hi; rw [hz' p hi]; exact (right a' e p hi).pos
  · intro p hi; rw [hz p hi]; exact (left a p hi).zb
  · intro p hi; rw [hz' p hi]; exact (right a' e p hi).zb
  · intro p hi; rw [hx p hi,hz p hi]; exact (left a p hi).eq
  · intro p hi; rw [hx p hi,hz' p hi]; exact (right a' e p hi).eq
  · intro p hi
    rw [hx p hi]
    exact mem_product.mpr ⟨r.square (left a p hi) a.bound (u.boundP p hi),
      r.square (right a' e p hi) a'.bound (u.boundM p hi)⟩
  · intro p hi
    rw [hx p hi]
    exact h1 _ (r.innerPair (left a p hi) a.bound (u.boundP p hi))
      (r.innerPair (right a' e p hi) a'.bound (u.boundM p hi))
  · intro p hi q hq
    rw [hx p hi,hz p hi]
    exact u.left_sign a hT hi hq
  · intro p hi q hq
    rw [hx p hi,hz' p hi]
    exact u.right_sign a' hV e hi hq
  · intro p hi
    have hs := r.size u.hl u.hk u.hlb u.hkb a.bound a'.bound (left a p hi) (right a' e p hi)
    have hb := r.quad_bounds u.hl k (left a p hi) (right a' e p hi)
    have hc := H _ rfl hs
    simp only [joint,surface,Dual.quad] at hs hb hc
    simp only [surface,Dual.quad,hz p hi,hz' p hi]
    exact ⟨hb,fun x _ => h0 x,hs,hc⟩

#print axioms RowArithmetic.dual
end
end FourSelmer.NormGrid
