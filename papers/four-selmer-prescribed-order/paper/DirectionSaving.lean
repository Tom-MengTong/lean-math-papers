import MomentPower

/-! Quantitative transfer from mass and residue discrepancies to
one direction. The numerical margins absorb the o(1) in the paper
once it fits inside the two indicated finite inequalities. -/
open Real Finset
namespace FourSelmer.Replace
noncomputable section

def rangeOK (h k : ℕ) (a : ℝ) : Prop :=
  (k = 10*h ∧ a ≤ 425) ∨ (k = 40*h ∧ a ≤ 1700)

theorem numerical_budget {h k : ℕ} {a σ L Y : ℝ}
    (hc : rangeOK h k a) (hσ : 19/100 ≤ σ) (hL : 1000000 * (h:ℝ)^2 ≤ L)
    (hY : 0 ≤ Y) :
    Y * exp (a * (h:ℝ)^2) ≤ Y * exp (85/2*(h:ℝ)*k) ∧
    Y * exp (a * (h:ℝ)^2) * exp (-σ*L) ≤ Y * exp (-(69/2)*(h:ℝ)*k) := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hi := mul_le_mul_of_nonneg_right hσ hL0
  rw [mul_assoc Y,← exp_add]
  constructor
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hY
    rcases hc with ⟨rfl,ha⟩|⟨rfl,ha⟩ <;> push_cast <;>
      nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (h:ℝ))]
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hY
    rcases hc with ⟨rfl,ha⟩|⟨rfl,ha⟩ <;> push_cast <;>
      nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (h:ℝ))]

variable {P X Q G : Type} [Fintype Q] [Nonempty Q] [Fintype G] [DecidableEq G]

theorem direction_saving {h k : ℕ} {a σ B Y : ℝ} {S : Finset P} {T : Finset X}
    {ξ : P → X} {c : P → ℂ} {w : X → ℝ} {g : X → G}
    {d : G → ℝ} {ψ : Q → X → ℂ}
    (hh : 100 ≤ h) (hB : 0 < B) (hL : 1000000 * (h:ℝ)^2 ≤ log B)
    (hc : rangeOK h k a) (hσ : 19/100 ≤ σ)
    (hn : exp (78*(h:ℝ)) ≤ Fintype.card Q) (hs : (S.card:ℝ) ≤ Y)
    (hw : ∀ x ∈ T, 0 ≤ w x) (he : ∀ p ∈ S, ξ p ∈ T)
    (hw' : ∀ p ∈ S, 1 ≤ w (ξ p)) (hi : Set.InjOn ξ S)
    (ha : ∀ p ∈ S, ‖c p‖ ≤ 1) (hψ : ∀ q x, x ∈ T → ‖ψ q x‖ ≤ 1)
    (hd : ∀ γ, 0 ≤ d γ)
    (hmass : ∑ x ∈ T, w x ≤ Y * exp (a * (h:ℝ)^2))
    (herr : ∑ γ, d γ ≤ Y * exp (a * (h:ℝ)^2) * B^(-σ))
    (hmodel : ∀ s : Slot k → Q, hasSingleton s → groupCondition T w ψ g d s) :
    outerMean S c ξ ψ ≤ Y * exp (-17*(h:ℝ)) := by
  have hY : 0 ≤ Y := (Nat.cast_nonneg _).trans hs
  have hk : 0 < k ∧ k ≤ 40*h := by unfold rangeOK at hc; omega
  obtain ⟨hm,he'⟩ := numerical_budget hc hσ hL hY
  rw [Real.rpow_def_of_pos hB,mul_comm (log B)] at herr
  exact power_saving hh hk.1 hk.2 hY (Nat.cast_nonneg _) hs hn
    (hmass.trans hm) (herr.trans he')
    (grouped_outer hk.1 hw he hw' hi ha hψ hd hmodel)

#print axioms direction_saving
#print axioms numerical_budget
end
end FourSelmer.Replace
