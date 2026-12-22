import TwistScore
import PeriodCauchy

open Finset
noncomputable section
namespace FourSelmer.Signs

def table (l k : ℤ) (u : ℕ → ℕ → ℕ → ℂ) (t : ℕ) : Period.Tests :=
  fun d x => test t (u t) (residue l k d x)

def gap (P D : Finset ℕ) (a h : ℕ) (l k : ℤ) (t : ℕ → ℕ)
    (α w : ℕ → ℂ) (u : ℕ → ℕ → ℕ → ℂ) :=
  ∑ i ∈ P, α i * ∑ d ∈ D, w d *
    (test (t i) (u (t i)) (scoreAt l k d (a+i)) - target h (t i) (u (t i)))

lemma one_gap (P : Finset ℕ) (a f g : ℕ → ℂ) {e : ℝ}
    (ha : ∀ i ∈ P, ‖a i‖ ≤ 1) (he : ∀ i ∈ P, ‖f i - g i‖ ≤ e) :
    ‖(∑ i ∈ P, a i * f i) - ∑ i ∈ P, a i * g i‖ ≤ (P.card:ℝ)*e := by
  rw [←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [←mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha i hi)).trans (he i hi)

theorem split_gap {Z h : ℕ} {Q : Finset ℕ} {L : ℝ} {l k : ℤ}
    (hq : Pool Z Q) (hp : 0 < L)
    (ha : ∀ q ∈ Q, (l:ZMod q) ≠ 0 ∧ (k:ZMod q) ≠ 0 ∧ L ≤ q)
    (P : Finset ℕ) (a : ℕ) (t : ℕ → ℕ) (α w : ℕ → ℂ) (u : ℕ → ℕ → ℕ → ℂ)
    (hα : ∀ i ∈ P, ‖α i‖ ≤ 1) (hw : ∀ d ∈ twists (2*h) Q, ‖w d‖ ≤ 1)
    (hu : ∀ t r n, ‖u t r n‖ ≤ 1) :
    let D := twists (2*h) Q
    ‖gap P D a h l k t α w u - Period.sample P D a t α
      (fun j => Period.centered w (table l k u j))‖ ≤
      P.card * (D.card:ℝ) * (5*(2*h:ℕ)/L) := by
  intro D
  unfold gap Period.sample Period.total
  rw [mul_assoc]
  refine one_gap P α _ _ hα ?_
  intro i hi
  unfold Period.centered
  refine one_gap D w _ _ hw ?_
  intro d hd
  have hv : table l k u (t i) d (↑(a+i)) =
      test (t i) (u (t i)) (scoreAt l k d (a+i)) :=
    congrArg (test (t i) (u (t i))) ((chain_twist hq ha hd).2 (a+i))
  rw [hv,sub_sub_sub_cancel_left]
  exact twist_mean hq hp ha hd (t i) (u (t i)) (hu _)
#print axioms split_gap
end FourSelmer.Signs
