import BagCoin
open Finset
noncomputable section
namespace FourSelmer.Signs

lemma pmass (n : ℕ) : ∑ j ∈ range (n+1), prob n j = 1 := by
  unfold prob
  rw [←sum_div,←Nat.cast_sum,Nat.sum_range_choose]
  push_cast
  exact div_self (by positivity)

def shifted (t j : ℕ) : ℕ := j+1-t

def test (t : ℕ) (u : ℕ → ℕ → ℂ) (j : ℕ) :=
  TestLaw.model (shifted t j) (u (shifted t j))

def target (h t : ℕ) (u : ℕ → ℕ → ℂ) :=
  ∑ j ∈ range (4*h+1), (prob (4*h) j:ℂ)*test t u j

theorem crt_binom {Q : ℝ} (hp : 0 < Q) {d h : ℕ} [NeZero d] {z : ZMod d → ℕ}
    (H : Chain Q d (2*h) z) (t : ℕ) (u : ℕ → ℕ → ℂ) (hu : ∀ r k, ‖u r k‖ ≤ 1) :
    ‖avg d (fun x => test t u (z x)) - target h t u‖ ≤ 5*(2*h:ℕ)/Q := by
  have hv := H.compare hp
  have ht := hv.2 (test t u)
    (fun j => TestLaw.model_norm _ _ (hu _))
  rw [coin_binom,show 2*(2*h) = 4*h by omega] at ht
  simpa only [zero_add,target] using ht
#print axioms crt_binom
end FourSelmer.Signs
