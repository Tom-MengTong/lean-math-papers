import PrimeGaps07998.SaddleTile

/-! A uniform transition formula including every integral end point. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Osc Finset Real

theorem assemble (p : ℤ → ℤ) (v F T : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b)
    (hp : ∀ i ∈ Icc a (b-1), p i ≤ p (i+1)) :
    p a ≤ p b ∧
    (∑ k ∈ Icc a (b-1), ((∑ q ∈ Ioc (p k) (p (k+1)), v q) - F k - (T k - T (k+1)))) =
       (∑ q ∈ Ioc (p a) (p b), v q) - (∑ k ∈ Icc a (b-1), F k) - (T a - T b) := by
  induction b, hab using Int.leInduction with
  | base =>
    rw [Icc_eq_empty_of_lt (by omega : a-1 < a)]
    simp
  | succ b hb ih =>
    have hn := hp b (mem_Icc.mpr (by omega))
    obtain ⟨hl,he⟩ := ih fun i hi => hp i (by simp only [mem_Icc] at *;omega)
    refine ⟨hl.trans hn,?_⟩
    have hc : Icc a (b+1-1) = insert b (Icc a (b-1)) := by
      ext x; simp only [mem_Icc,mem_insert];omega
    have hd : Disjoint (Ioc (p a) (p b)) (Ioc (p b) (p (b+1))) := by
      apply disjoint_left.mpr
      exact fun x hx hy => not_lt_of_ge (mem_Ioc.mp hx).2 (mem_Ioc.mp hy).1
    have hb' : b ∉ Icc a (b-1) := by simp only [mem_Icc];omega
    rw [hc,sum_insert hb',he,sum_insert hb',← Ioc_union_Ioc_eq_Ioc hl hn,sum_union hd]
    ring

def leading (A Q s r l : ℝ) : ℂ :=
  (r:ℂ) * ((tent Q s:ℂ) * e (2*l*s) * gauss A Q l)

namespace Centre
variable {A Q s r X : ℝ} (h : Centre A Q s r)
include h

theorem near_bound (l : ℕ) (hl : 1 ≤ (l:ℝ)) (hX : X = (l:ℝ)*s^2) :
    ‖(∑ q ∈ near A Q s r, value Q X q) - leading A Q s r l‖ ≤ 13002*l*A := by
  let f := fun k : ℤ => (r:ℂ)*model Q s l k
  let g := boundary Q s r l
  have hs : (∑ k ∈ band A, f k) = leading A Q s r l := by
    simp only [f,model,leading,gauss,← mul_sum]
  have ht := (assemble (pos Q s r) (value Q X) f g
    (by have := h.rad_pos; omega : -radius A ≤ radius A) (fun _ hk => h.advance hk)).2
  have hr : ‖(∑ q ∈ near A Q s r, value Q X q) - leading A Q s r l -
      (g (-radius A) - g (radius A))‖ ≤ 13000*l*A := by
    rw [← hs,near,band,← ht]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => h.tile_error l hl hX hk).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have := h.ap
    exact (mul_le_mul_of_nonneg_right h.count (by positivity : 0 ≤ 6500*l/A)).trans_eq
      (by field_simp; ring)
  have hu : ‖g (-radius A) - g (radius A)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (boundary_bound _ _ _ _ _) (boundary_bound _ _ _ _ _)).trans_eq (by norm_num)
  have hx := (norm_add_le _ _).trans (add_le_add hr hu)
  rw [sub_add_cancel] at hx
  refine hx.trans ?_
  nlinarith only [one_le_mul_of_one_le_of_one_le hl h.a1]

end Centre
end PrimeGaps.Saddle
