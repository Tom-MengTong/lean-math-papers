import Denominator
import DirectionSaving

/-! Package one norm calculation for a fixed list of other positions.
The data may vary between cells. The map of rows, coefficients and
denominators in a cell cannot depend on the prime being moved. -/
open Finset Real
namespace FourSelmer.Replace
noncomputable section

structure Cell where
  P : Type
  X : Type
  S : Finset P
  T : Finset X
  ξ : P → X
  c : P → ℂ
  w : X → ℝ
  ψ : ℕ → X → ℂ
  z : P → ℕ
  labels : ℕ
  g : X → Fin labels
  d : Fin labels → ℝ

namespace Cell
variable {Q : Finset ℕ} {h : ℕ} {B Y : ℝ}

def test (t : Cell) (Q : Finset ℕ) (q : Q) := t.ψ q.val

def Valid (t : Cell) (Q : Finset ℕ) (h : ℕ) (B Y : ℝ) : Prop :=
  (t.S.card:ℝ) ≤ Y ∧ (∀ p ∈ t.S, 0 < t.z p ∧ (t.z p:ℝ) ≤ exp (161*(h:ℝ)^2)) ∧
  (∀ x ∈ t.T, 0 ≤ t.w x) ∧ (∀ p ∈ t.S, t.ξ p ∈ t.T) ∧
  (∀ p ∈ t.S, 1 ≤ t.w (t.ξ p)) ∧ Set.InjOn t.ξ t.S ∧
  (∀ p ∈ t.S, ‖t.c p‖ ≤ 1) ∧ (∀ q x, x ∈ t.T → ‖t.test Q q x‖ ≤ 1) ∧
  (∀ γ, 0 ≤ t.d γ) ∧
  ∃ (k : ℕ) (a σ : ℝ), rangeOK h k a ∧ 19/100 ≤ σ ∧
    (∑ x ∈ t.T, t.w x ≤ Y * exp (a * (h:ℝ)^2)) ∧
    (∑ γ, t.d γ ≤ Y * exp (a * (h:ℝ)^2) * B^(-σ)) ∧
    ∀ s : Slot k → Q, hasSingleton s → groupCondition t.T t.w (t.test Q) t.g t.d s

def cost (t : Cell) (q : ℕ) :=
  ‖∑ p ∈ t.S, t.c p * t.ψ q (t.ξ p)‖ + omitted t.S t.z q

theorem cost_sum (H : Statistics h Q) (hQ : highPrimes h Q) (hh : 100 ≤ h)
    (hB : 0 < B) (hL : 1000000*(h:ℝ)^2 ≤ log B) {t : Cell} (hv : t.Valid Q h B Y) :
    ∑ q ∈ Q, t.cost q ≤ 2 * (Q.card:ℝ) * (Y * exp (-17*(h:ℝ))) := by
  obtain ⟨hs,hz,hw,he,hw',hi,ha,hψ,hd,k,a,σ,hc,hσ,hmass,herr,hm⟩ := hv
  have hn : 0 < (Q.card:ℝ) := (exp_pos _).trans_le H.large
  have : Nonempty (↥Q) := Finset.card_pos.mp (Nat.cast_pos.mp hn) |>.coe_sort
  have hu := direction_saving hh hB hL hc hσ
    (by simpa only [Fintype.card_coe] using H.large :
      exp (78*(h:ℝ)) ≤ (Fintype.card (↥Q):ℝ))
    hs hw he hw' hi ha hψ hd hmass herr hm
  have hsum : ∑ q ∈ Q, ‖∑ p ∈ t.S, t.c p * t.ψ q (t.ξ p)‖ ≤
      (Q.card:ℝ) * (Y * exp (-17*(h:ℝ))) := by
    rw [outerMean,Fintype.card_coe,div_le_iff₀ hn] at hu
    rw [mul_comm (Q.card:ℝ)]
    rw [← sum_coe_sort Q (fun q => ‖∑ p ∈ t.S, t.c p * t.ψ q (t.ξ p)‖)]
    exact hu
  unfold cost
  rw [sum_add_distrib,mul_assoc,two_mul]
  exact add_le_add hsum (omitted_cost H hQ (by omega) hs hz)

#print axioms cost_sum
end Cell
end
end FourSelmer.Replace
