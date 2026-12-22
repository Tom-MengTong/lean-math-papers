import EvenExpansion

/-! Combining the counting error for tuples with a singleton and the
total weight for the remaining tuples. All inequalities retain the
normalizing factor on the left, so there is no extraction of roots here. -/
open Finset
namespace FourSelmer.Replace
noncomputable section

variable {X Q : Type} [Fintype Q] [Nonempty Q]

theorem moment_nonneg {T : Finset X} {w : X → ℝ}
    (hw : ∀ x ∈ T, 0 ≤ w x) (b : ℕ) (V : X → ℂ) :
    0 ≤ moment b T w V :=
  sum_nonneg fun _ hx => mul_nonneg (hw _ hx) (pow_nonneg (norm_nonneg _) _)

def hasSingleton {α : Type} (s : α → Q) : Prop :=
  ∃ i, ∀ j, s j = s i → j = i

private theorem mem_collision {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    {s : α → ι} (h : repeats s) : s ∈ collisions α ι := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,h⟩

theorem sum_split {k : ℕ} {C : (Slot k → Q) → ℂ} {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hm : ∀ s, ‖C s‖ ≤ M)
    (hd : ∀ s, hasSingleton s → ‖C s‖ ≤ D) :
    ‖∑ s, C s‖ ≤ (k:ℝ)^(2*k) * (Fintype.card Q:ℝ)^k * M +
      (Fintype.card Q:ℝ)^(2*k) * D := by
  classical
  let K := collisions (Slot k) Q
  have hc : (K.card:ℝ) ≤ (k:ℝ)^(2*k) * (Fintype.card Q:ℝ)^k := by
    exact_mod_cast collision_bound (ι := Q) (slot_card k)
  have hcard : Fintype.card (Slot k → Q) = Fintype.card Q^(2*k) := by
    rw [Fintype.card_fun,slot_card]
  calc
    _ ≤ ∑ s, ‖C s‖ := norm_sum_le _ _
    _ ≤ ∑ s : Slot k → Q, ((if s ∈ K then M else 0) + D) := by
      refine sum_le_sum fun s _ => ?_
      by_cases hs : s ∈ K
      · rw [ite_eq_left hs]
        exact (hm _).trans (le_add_of_nonneg_right hD)
      · rw [ite_eq_right hs,zero_add]
        exact hd s (unique_position fun h => hs (mem_collision h))
    _ = (K.card:ℝ) * M + (Fintype.card Q:ℝ)^(2*k) * D := by
      rw [sum_add_distrib, ← sum_filter, show univ.filter (· ∈ K) = K by ext; simp]
      simp only [sum_const,card_univ,nsmul_eq_mul,hcard,Nat.cast_pow]
    _ ≤ _ := by gcongr

/-- Exact normalized mass bound, conditional on a discrepancy estimate
for those tuples with a singleton. The counting error occurs once. -/
theorem moment_split {k : ℕ} {T : Finset X} {w : X → ℝ}
    {a : Q → ℂ} {ψ : Q → X → ℂ} {D : ℝ}
    (hw : ∀ x ∈ T, 0 ≤ w x) (ha : ∀ q, ‖a q‖ = 1)
    (hψ : ∀ q x, x ∈ T → ‖ψ q x‖ ≤ 1)
    (hD : 0 ≤ D) (hd : ∀ s : Slot k → Q, hasSingleton s →
      ‖correlation T w a ψ s‖ ≤ D) :
    (Fintype.card Q:ℝ)^(2*k) * moment (2*k) T w (signedAverage a ψ) ≤
      (k:ℝ)^(2*k) * (Fintype.card Q:ℝ)^k * (∑ x ∈ T, w x) +
      (Fintype.card Q:ℝ)^(2*k) * D := by
  have h := sum_split (sum_nonneg hw) hD (correlation_le hw ha hψ) hd
  rw [← expansion, norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg (moment_nonneg hw _ _)] at h
  exact h

#print axioms sum_split
#print axioms moment_split
end
end FourSelmer.Replace
