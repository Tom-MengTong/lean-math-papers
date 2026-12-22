import Density
import AllowedClasses
import Exceptions
import ThinningBound
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! All pool size hypotheses discharged by the PNT in a single fixed class.
No uniformity in the modulus M is needed here. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)}

theorem window_density (ha : Allowed A) (hne : A.Nonempty) :
    ∀ᶠ h : ℕ in atTop, cutoff h ≤ (400*(M.totient : ℝ))*h*(window A h).card := by
  obtain ⟨a,h⟩ := hne
  have hc : a.val.Coprime M :=
    (ZMod.isUnit_iff_coprime a.val M).mp (by simpa using ha.units a h)
  exact density_from_limit h (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hc)

/-- The finite conclusions needed for the replacement argument. -/
structure Statistics (h : ℕ) (Q : Finset ℕ) : Prop where
  pool : Pool ⌊cutoff h⌋₊ Q
  large : exp (78*h) ≤ (Q.card : ℝ)
  size : ∀ i ≤ 2*h, 10 * (4^i * threshold h) ≤ 9*Q.card
  tuples : ∀ i ≤ 2*h, 0 < count i Q ∧
    exp (-paperLoss h i) * model i Q.card ≤ count i Q ∧
    count i Q ≤ exp (paperLoss h i) * model i Q.card
  weighted : ∀ i ≤ 2*h, ∀ g : ℕ, Q.card ≤ 4 * (negative Q g).card →
    weightedCount i Q (negative Q g) ≤
    (exp 2 * (9/10 : ℝ)^i + 400 / (Q.card : ℝ)) * count i Q

theorem window_statistics (ha : Allowed A) (hne : A.Nonempty) :
    ∀ᶠ h : ℕ in atTop, Statistics h (window A h) := by
  filter_upwards [window_density ha hne,manuscript_clique,manuscript_penalty,
    eventually_ge_atTop (1:ℕ),eventually_ge_atTop ⌈400*(M.totient:ℝ)⌉₊] with h hd hc hw hh hφ
  have hn := density_floor ((Nat.le_ceil _).trans (Nat.cast_le.mpr hφ)) hd
  have hs := fun i (hi : i ≤ 2*h) => density_threshold hh hn hi
  have hp : 0 < ((window A h).card:ℝ) := (exp_pos _).trans_le hn
  refine ⟨ha.pool h,hn,hs,?_,fun i hi => hw i hi _ (ha.pool h) (hs i hi)
    (Nat.cast_pos.mp hp)⟩
  intro i hi
  have hsz := hs i hi
  have hbounds := hc i hi _ (ha.pool h) (by omega)
  exact ⟨lt_of_lt_of_le (by unfold model; positivity) hbounds.1,hbounds⟩

theorem paper_statistics (d : 8 ∣ M) (B : Finset ℕ) :
    ∀ᶠ h : ℕ in atTop, Statistics h (window (classes M B) h) :=
  window_statistics (classes_allowed d B) ⟨_,class_one d B⟩

theorem window_exceptions (weighted : WeightedBV) (ha : Allowed A) (hne : A.Nonempty)
    (D r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ G : Finset ℕ,
      (∀ g ∈ G, Exception M D h (window A h) g) →
        (∑ g ∈ G, (g : ℝ)⁻¹) * (h:ℝ)^r ≤ C := by
  have hφ : 0 < (M.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  obtain ⟨C,hC,H⟩ := exceptions_negligible weighted ha
    (show 0 < 400*(M.totient:ℝ) by positivity) D r
  exact ⟨C,hC,(window_density ha hne).mp H⟩

#print axioms window_density
#print axioms paper_statistics
#print axioms window_exceptions
end
end FourSelmer
