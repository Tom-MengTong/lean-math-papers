import PrimeGaps07998.Stroke

/-! Exact summation on occupied lines and the charge for their number. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Lines Finset
variable {N K D j i C : ℝ} {p : Point} {a b : ℕ} {z t : ℤ}

def quotient (j i : ℝ) (p : Point) := delta j i p / ((p.1:ℝ)*p.2)

namespace Direction
variable (d : Direction N K D j i)

theorem fiber_sum (hp : p ∈ d.fiber a b z)
    (hs : ∀ x ∈ Set.Icc 0 (t:ℝ), Fits (d.line p C) a b D x)
    (hu : ∀ y ∈ d.fiber a b z, ∃ u ∈ Icc (0:ℤ) t, d.through p y u)
    (F : ℝ → ℂ) :
    (∑ k ∈ Icc (0:ℤ) t, F ((d.line p C).ratio k)) =
    ∑ y ∈ d.fiber a b z, F (quotient j i y) := by
  have he (k : ℤ) (hk : k ∈ Icc (0:ℤ) t) :=
    d.full C (t:=k) (hs _ (by rw [Set.mem_Icc];exact_mod_cast (mem_Icc.mp hk)))
  refine sum_bij (fun k _ => d.along p k) ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_filter.mpr ⟨(he k hk).2,(d.through_key (he k hk).1).trans (mem_filter.mp hp).2⟩
  · intro k hk l hl e
    exact d.through_unique (he k hk).1 (e.symm ▸ (he l hl).1)
  · intro y hy
    obtain ⟨k,hk,e⟩ := hu y hy
    exact ⟨k,hk,d.through_point e⟩
  · intro k hk
    obtain ⟨hm,hn,hd⟩ := d.evaluate C (he k hk).1
    rw [Line.ratio,hm,hn,hd,quotient]

theorem combine (ha : N ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*N) (C : ℝ) (F : ℝ → ℂ)
    {R : ℝ} (hr : 0 ≤ R)
    (hu : ∀ (s : Line) (t : ℤ), s.Block d.T K N D j i 1 → s.C = C → 0 ≤ t →
      (∀ y ∈ Set.Icc 0 (t:ℝ), s.Piece N D y) →
      ‖∑ k ∈ Icc (0:ℤ) t, F (s.ratio k)‖ ≤ R*d.T) :
    ‖∑ p ∈ strip j i D a b, F (quotient j i p)‖ ≤ R*(9*N*D/K) := by
  let S := strip j i D a b
  have hh (z : ℤ) (hz : z ∈ S.image d.key) :
      ‖∑ y ∈ d.fiber a b z, F (quotient j i y)‖ ≤ R*d.T := by
    obtain ⟨p,t,hp,ht,hs,hw⟩ := d.limits C z hz
    rw [← d.fiber_sum hp hs hw]
    exact hu _ t (d.block p C) rfl ht fun y hy => (hs _ hy).piece ha hb
  have hm (p : Point) (hp : p ∈ S) : d.key p ∈ S.image d.key := mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (d.count hb) hr

end Direction
end PrimeGaps.Strips
