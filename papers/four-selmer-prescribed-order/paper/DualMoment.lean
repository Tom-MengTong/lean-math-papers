import BitFourier
import Mathlib.Analysis.MeanInequalities

/-! Absolute values outside the prime rows and before the average over the
moving prime. Only an even (or positive integral) moment is enlarged. -/
open Finset
namespace FourSelmer.Replace
noncomputable section

variable {P X Q : Type} [Fintype Q]

def moment (b : ℕ) (T : Finset X) (w : X → ℝ) (V : X → ℂ) :=
  ∑ x ∈ T, w x * ‖V x‖^b

def signedAverage (a : Q → ℂ) (ψ : Q → X → ℂ) (x : X) :=
  mean fun q => a q * ψ q x

def outerMean (S : Finset P) (c : P → ℂ) (ξ : P → X) (ψ : Q → X → ℂ) :=
  (∑ q : Q, ‖∑ p ∈ S, c p * ψ q (ξ p)‖) / (Fintype.card Q : ℝ)

theorem outer_nonneg (S : Finset P) (c : P → ℂ) (ξ : P → X) (ψ : Q → X → ℂ) :
    0 ≤ outerMean S c ξ ψ :=
  div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

/-- The same row coefficient c is used for *all* q. The variable phase
realizing the absolute value may depend on the moving prime. -/
theorem dualize (S : Finset P) (c : P → ℂ) (ξ : P → X) (ψ : Q → X → ℂ) :
    ∃ a : Q → ℂ, (∀ q, ‖a q‖ = 1) ∧
      outerMean S c ξ ψ = ‖∑ p ∈ S, c p * signedAverage a ψ (ξ p)‖ := by
  choose a ha he using fun q => Complex.exists_norm_eq_mul_self
    (∑ p ∈ S, c p * ψ q (ξ p))
  refine ⟨a,ha,?_⟩
  have hx : (outerMean S c ξ ψ : ℂ) = ∑ p ∈ S, c p * signedAverage a ψ (ξ p) := by
    simp only [outerMean,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
      signedAverage,mean,← mul_div_assoc,← Finset.sum_div,he,mul_sum]
    rw [sum_comm]
    refine congrArg (fun z : ℂ => z / (Fintype.card Q : ℂ)) ?_
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => mul_left_comm _ _ _
  rw [← hx,Complex.norm_real,Real.norm_of_nonneg (outer_nonneg _ _ _ _)]

theorem holder_power {b : ℕ} (hb : 1 ≤ b) (S : Finset P) (z : P → ℂ) :
    ‖∑ p ∈ S, z p‖^b ≤ (S.card:ℝ)^(b-1) * ∑ p ∈ S, ‖z p‖^b := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S (f := fun p => ‖z p‖)
    (show 1 ≤ (b:ℝ) by exact_mod_cast hb) (fun _ _ => norm_nonneg _)
  rw [show (b:ℝ)-1 = ((b-1:ℕ):ℝ) by rw [Nat.cast_sub hb,Nat.cast_one]] at h
  simp only [Real.rpow_natCast] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans h

/-- T may be the disjoint union over group labels. Injectivity is needed
only on S. No cancellation is assumed on the enlarged row set. -/
theorem enlarge_moment {S : Finset P} {T : Finset X} {w : X → ℝ}
    {ξ : P → X} {c : P → ℂ} (hw : ∀ x ∈ T, 0 ≤ w x)
    (he : ∀ p ∈ S, ξ p ∈ T) (hw' : ∀ p ∈ S, 1 ≤ w (ξ p))
    (hi : Set.InjOn ξ S) (hc : ∀ p ∈ S, ‖c p‖ ≤ 1) (V : X → ℂ) (b : ℕ) :
    ∑ p ∈ S, ‖c p * V (ξ p)‖^b ≤ moment b T w V := by
  classical
  have hs : S.image ξ ⊆ T := image_subset_iff.mpr he
  calc
    _ ≤ ∑ p ∈ S, w (ξ p) * ‖V (ξ p)‖^b := by
      refine sum_le_sum fun p hp => ?_
      rw [norm_mul]
      exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hc p hp)) b).trans
          (le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) _) (hw' p hp))
    _ = ∑ x ∈ S.image ξ, w x * ‖V x‖^b := (sum_image (f := fun x => w x * ‖V x‖^b) hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun x hx _ =>
      mul_nonneg (hw _ hx) (pow_nonneg (norm_nonneg _) _)

/-- Equation (hold) in power form; the left side keeps the absolute value
inside the moving-prime average. -/
theorem outer_moment {S : Finset P} {T : Finset X} {w : X → ℝ}
    {ξ : P → X} {c : P → ℂ} (hw : ∀ x ∈ T, 0 ≤ w x)
    (he : ∀ p ∈ S, ξ p ∈ T) (hw' : ∀ p ∈ S, 1 ≤ w (ξ p))
    (hi : Set.InjOn ξ S) (hc : ∀ p ∈ S, ‖c p‖ ≤ 1) (ψ : Q → X → ℂ)
    {b : ℕ} (hb : 1 ≤ b) :
    ∃ a : Q → ℂ, (∀ q, ‖a q‖ = 1) ∧
      (outerMean S c ξ ψ)^b ≤ (S.card:ℝ)^(b-1) * moment b T w (signedAverage a ψ) := by
  obtain ⟨a,ha,eq⟩ := dualize S c ξ ψ
  refine ⟨a,ha,?_⟩
  rw [eq]
  exact (holder_power hb S _).trans (mul_le_mul_of_nonneg_left
    (enlarge_moment hw he hw' hi hc _ b) (by positivity))

#print axioms outer_moment
end
end FourSelmer.Replace
