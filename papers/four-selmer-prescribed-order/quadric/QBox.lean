import QCover
/-! An absolute bound for the number of literal integer points,
including singular representations and zero coordinates. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Box
noncomputable section

def linear (x : Pair) : Pair := (x.1-x.2,x.1+x.2)

lemma linear_inj : Function.Injective linear := by
  rintro ⟨x,y⟩ ⟨z,t⟩ e
  simp only [linear,Prod.mk.injEq] at e ⊢
  omega

lemma linear_bounds {P : ℕ} {x : Pair} (h : x ∈ square P) :
    (linear x).1.natAbs ≤ 4*P ∧ (linear x).2.natAbs ≤ 4*P := by
  simp only [linear,square,Quad.interval,mem_product,mem_Icc] at h ⊢
  omega

lemma difference (P : ℕ) : energy P diff ≤ (cover (4*P)).card := by
  refine card_le_card_of_injOn (fun p : Pt => (linear p.1,linear p.2)) ?_ ?_
  · intro x hx
    obtain ⟨hm,he⟩ := mem_filter.mp hx
    have h := mem_product.mp (show x ∈ square P ×ˢ square P from hm)
    obtain ⟨h1,h2⟩ := linear_bounds h.1
    obtain ⟨h3,h4⟩ := linear_bounds h.2
    apply classify h1 h2 h3 h4
    simp only [linear,diff] at he ⊢
    linarith
  · intro x _ y _ e
    exact Prod.ext (linear_inj (Prod.mk.inj e).1) (linear_inj (Prod.mk.inj e).2)

lemma numeric {p : ℝ} (hp : 1 ≤ p) :
    9*(4*p)^2 + 108*(4*p)^2 * (1+log (4*p)) ≤ 7200*p^2 * log (2*p) := by
  have hl : log 2 ≤ log (2*p) := log_le_log (by norm_num) (by linarith)
  have hh : (1:ℝ) ≤ 2*log (2*p) := by linarith [log_two_gt_d9]
  rw [show 4*p = 2*(2*p) by ring,log_mul (by norm_num) (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg p),mul_le_mul_of_nonneg_left hh (sq_nonneg p)]

theorem points (G : Quad) (h : G.Size) :
    (G.T.card:ℝ) ≤ 7200*G.P^2 * log (2*G.P) := by
  have hp : 1 ≤ G.P := by have := h.big; omega
  refine (Nat.cast_le.mpr ((total G h).trans (difference G.P))).trans
    ((count_cover (by omega)).trans ?_)
  push_cast
  exact numeric (by exact_mod_cast hp)

#print axioms points
end
end FourSelmer.Arc.Box
