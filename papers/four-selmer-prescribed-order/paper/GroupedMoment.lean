import ResidueProjection

/-! Resolve each singleton word on the disjoint union of labels.
Within a label a local test may vanish outright, e.g. because of
a forbidden denominator. Other labels may use different moduli. -/
open Finset
namespace FourSelmer.Replace
noncomputable section
variable {Q X G P : Type} {k : ℕ} {s : Slot k → Q}
variable {T : Finset X} {w : X → ℝ} {ψ : Q → X → ℂ}

/-- One forbidden factor suffices in either half of a word. -/
theorem void_bound (a : Q → ℂ)
    (hv : ∀ x ∈ T, ∃ i, ψ (s i) x = 0) : correlation T w a ψ s = 0 := by
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨i,hi⟩ := hv x hx
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) ?_)
  rcases i with i|i <;> simp [entry,hi]

variable [Fintype G] [DecidableEq G]

def groupCondition (T : Finset X) (w : X → ℝ) (ψ : Q → X → ℂ)
    (g : X → G) (d : G → ℝ) (s : Slot k → Q) : Prop :=
  ∀ γ, let U := T.filter (fun x => g x = γ)
       (∀ x ∈ U, ∃ i, ψ (s i) x = 0) ∨ residueModel s U w ψ (d γ)

theorem grouped_bound {g : X → G} {d : G → ℝ} {a : Q → ℂ}
    (ha : ∀ q, ‖a q‖ = 1) (hd : ∀ γ, 0 ≤ d γ)
    (h : groupCondition T w ψ g d s) :
    ‖correlation T w a ψ s‖ ≤ ∑ γ, d γ := by
  have he : correlation T w a ψ s =
      ∑ γ, correlation (T.filter (fun x => g x = γ)) w a ψ s :=
    (sum_fiberwise T g (fun x => (w x : ℂ) * word (fun q => a q * ψ q x) s)).symm
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun γ _ => ?_)
  rcases h γ with h0|h1
  · rw [void_bound a h0,norm_zero]; exact hd _
  · exact modeled_bound ha h1

variable [Fintype Q] [Nonempty Q]

/-- The moving-prime L¹ average in the manuscript, in power form.
All residue-counting hypotheses are on integer points, independent
of the choice of the absolute-value phases. -/
theorem grouped_outer {S : Finset P} {ξ : P → X} {c : P → ℂ} {g : X → G} {d : G → ℝ}
    (hk : 0 < k) (hw : ∀ x ∈ T, 0 ≤ w x)
    (he : ∀ p ∈ S, ξ p ∈ T) (hw' : ∀ p ∈ S, 1 ≤ w (ξ p))
    (hi : Set.InjOn ξ S) (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
    (hψ : ∀ q x, x ∈ T → ‖ψ q x‖ ≤ 1)
    (hd : ∀ γ, 0 ≤ d γ)
    (h : ∀ s : Slot k → Q, hasSingleton s → groupCondition T w ψ g d s) :
    (Fintype.card Q:ℝ)^(2*k) * outerMean S c ξ ψ ^ (2*k) ≤
      (S.card:ℝ)^(2*k-1) * ((k:ℝ)^(2*k) * (Fintype.card Q:ℝ)^k * (∑ x ∈ T, w x) +
        (Fintype.card Q:ℝ)^(2*k) * ∑ γ, d γ) := by
  obtain ⟨a,ha,hpow⟩ := outer_moment hw he hw' hi hc ψ (show 1 ≤ 2*k by omega)
  have hm := moment_split hw ha hψ (sum_nonneg fun γ _ => hd γ)
    (fun s hs => grouped_bound ha hd (h s hs))
  refine (mul_le_mul_of_nonneg_left hpow (by positivity :
    0 ≤ (Fintype.card Q:ℝ)^(2*k))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

#print axioms grouped_outer
#print axioms grouped_bound
end
end FourSelmer.Replace
