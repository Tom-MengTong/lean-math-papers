import PeriodCenter
import PeriodCauchy
import PeriodCost
import OverlapLaw
import Heights

/-! Remove arbitrary residue dependence from bounded weighted tests,
uniformly in the label function and the tests. The complete mean is
left untouched. No binomial or alternating distribution is assumed. -/
open Finset Real Filter
namespace FourSelmer.Period
noncomputable section

theorem remove_residues {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (ha : Allowed A) (hne : A.Nonempty) {κ B : ℝ}
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hb : 1 ≤ B) (r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let D := twists (2*h) (window A h)
      0 < D.card ∧ ∀ (P T : Finset ℕ) (a N : ℕ), P ⊆ range N →
      (N:ℝ) ≤ B*X → X ≤ B*log X*P.card → (T.card:ℝ) ≤ B*log X →
      ∀ (t : ℕ → ℕ), (∀ i ∈ P, t i ∈ T) →
      ∀ (α w : ℕ → ℂ) (F : ℕ → Tests),
        (∀ i ∈ P, ‖α i‖ ≤ 1) → (∀ d ∈ D, ‖w d‖ ≤ 1) →
        (∀ j ∈ T, ∀ d ∈ D, ∀ x, ‖F j d x‖ ≤ 1) →
        ‖sample P D a t α (fun j => centered w (F j))‖ / ((P.card:ℝ)*D.card)
          ≤ K / (log X)^r := by
  let s := ⌈r⌉₊
  let K := Replace.logCost (2*B*(1+B)) (4/κ) s
  have hb0 : 0 < B := by linarith
  have hK : 0 < K := by unfold K Replace.logCost; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [(height_tends hk).eventually (overlap_window ha hne),
    (height_tends hk).eventually (eventually_ge_atTop (1:ℕ)),
    eventually_ge_atTop (exp 1)] with X hD hh hx
  intro h D
  refine ⟨hD.1,?_⟩
  intro P T a N hp hn hs ht t hit α w F hα hw hf
  have xp := (exp_pos _).trans_le hx
  have hL := log_le_log (exp_pos 1) hx
  rw [log_exp] at hL
  have hl : 0 < log X := by linarith
  have hP : 0 < (P.card:ℝ) := by
    by_contra! h'
    rw [le_antisymm h' (Nat.cast_nonneg _),mul_zero] at hs
    exact xp.not_ge hs
  let C := (cutoff h)^(2*h)
  have hd (d : ℕ) (hd : d ∈ D) : (d:ℝ) ≤ C := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
    exact tuple_modulus_le (ha.pool h) hl
  have hp' (d : ℕ) (hd : d ∈ D) : 0 < d := twist_pos (ha.pool h) hd
  have he := average hp (Nat.cast_pos.mp hP) hD.1 a t hit α hα
    (fun j => centered w (F j)) (fun j hj => controlled hp' hd w hw (F j) (hf j hj)) hD.2.1
  have hl1 := height_bounds hk (by linarith [add_one_le_exp (1:ℝ)] : 1 ≤ X) hh
  have hu' : κ ≤ 1/1000000 := by norm_num at hu ⊢; linarith
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hlog : 1000000*(h:ℝ)^2 ≤ log X := by
    unfold h
    linarith [hl1.1,mul_le_mul_of_nonneg_right hu' hl.le]
  have hc : C^2 = exp (320*(h:ℝ)^2) := by
    unfold C cutoff
    rw [← exp_nat_mul,← exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (normalize (Nat.cast_nonneg _) hl hP hb hs ht hn (Nat.cast_nonneg _)
    (period_cost hh' xp hlog hc) he).trans ?_
  have hpow : (log X)^r ≤ (log X)^s := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hL (Nat.le_ceil r)
  refine le_trans ?_ (div_le_div_of_nonneg_left hK.le (rpow_pos_of_pos hl _) hpow)
  rw [le_div_iff₀ (by positivity)]
  exact Replace.log_absorb (Nat.cast_nonneg _) hl.le hl1.2 (by positivity) (by positivity) s

#print axioms remove_residues
end
end FourSelmer.Period
