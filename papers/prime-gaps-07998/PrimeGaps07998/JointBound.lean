import PrimeGaps07998.JointClose

/-! Reassemble both signs and the entire complementary strip. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Finset Real Ratios
open scoped ComplexConjugate

def bill (C U Q H V N K R B : ℝ) :=
  36*Q*K*N*(1+log (2*K)) + 2400000*R*K*N*(1+log R) + 16*price C H U V*K*N*B

variable {c C U Q H V Y N K R B w : ℝ} {a b : ℕ} {J : Finset ℕ} {f : ℕ → ℂ}

theorem Tower.all_terms (h : Tower c C U Q H V Y N K R B w) (g : Frame J a b K N)
    (hf : ∀ t ∈ J, ‖f t‖ ≤ 1) :
    ‖∑ x ∈ carrier J a b, ∑ y ∈ carrier J a b, jointTerm Q Y w f x y‖ ≤
      bill C U Q H V N K R B := by
  have hh := h.high_total g hf
  have ht := h.close_total (g.box h.k h.n) (fun y hy => hf y.1 (mem_product.mp hy).1)
  have hr : ‖∑ x ∈ carrier J a b, ∑ y ∈ carrier J a b, conj (positivePart Q Y w R f y x)‖ ≤
      8*price C H U V*K*N*B := by
    rw [sum_comm]
    simp only [← map_sum,RCLike.norm_conj]
    exact hh
  simp_rw [term_split h.rp Q Y w f,sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ht hh)) hr).trans_eq
    (by unfold bill;ring))

end PrimeGaps.Strips
