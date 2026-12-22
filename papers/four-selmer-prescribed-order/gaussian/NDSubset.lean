import NDBudget
open Real Finset
noncomputable section
namespace FourSelmer.Gaussian

def Thick (X u : ℝ) (P S : Finset ℕ) :=
  S ⊆ P ∧ (P.card:ℝ)/(log X)^u ≤ S.card

variable {u X : ℝ} {h n : ℕ} {P S : Finset ℕ}

lemma thick_full (H : Comparable h X) (hu : 0 ≤ u) (P : Finset ℕ) : Thick X u P P := by
  refine ⟨Subset.rfl,div_le_self (by positivity) ?_⟩
  exact Real.one_le_rpow (H.one.trans H.low) hu

lemma Thick.compare (H : Comparable h X) (hu : 0 ≤ u) (w : Thick X u P S) :
    (P.card:ℝ) ≤ (h:ℝ)^exponent u * S.card := by
  have d := (div_le_iff₀ (rpow_pos_of_pos H.log_pos u)).mp w.2
  rw [mul_comm] at d
  exact d.trans (mul_le_mul_of_nonneg_right (H.cover hu) (by positivity))

lemma Thick.pos (H : Comparable h X) (w : Thick X u P S) (hp : 0 < P.card) :
    0 < S.card := by
  have l := H.log_pos
  have e := (div_pos (by exact_mod_cast hp : (0:ℝ) < P.card) (rpow_pos_of_pos l u)).trans_le w.2
  exact_mod_cast e

lemma Thick.bad (H : Comparable h X) (hu : 0 ≤ u) (w : Thick X u P S)
    {t : ℕ → ℕ} (e : ((badLabels h P t).card:ℝ) ≤ saving h (n+exponent u)*P.card) :
    ((badLabels h S t).card:ℝ) ≤ saving h n*S.card := by
  have d : badLabels h S t ⊆ badLabels h P t := filter_subset_filter _ w.1
  refine (Nat.cast_le.mpr (card_le_card d)).trans (e.trans
    ((mul_le_mul_of_nonneg_left (w.compare H hu) (saving_pos H.pos _).le).trans_eq ?_))
  rw [←mul_assoc,saving_shift H.pos]

#print axioms Thick.bad
end FourSelmer.Gaussian
