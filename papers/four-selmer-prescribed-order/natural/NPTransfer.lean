import NPExternal
import NSSeparate

/-! A qualitative assertion on a single path identifies the mixture
weight. Its proof supplies no part of the error term. -/
open Real Finset Filter Topology FourSelmer.Flip FourSelmer.Natural
noncomputable section
open scoped Classical
namespace FourSelmer.Walk

variable {α : Type}
abbrev Laws := ℕ → Set Path → ℝ

def sample (s : ℕ → Finset α) (f : α → Path) : Laws :=
  fun N U => count (s N) f U / (s N).card

def project (P : Laws) : ℕ → Measure := fun N U => P N (pair ⁻¹' U)
def blend (β : ℝ) (S : Set Path) := β*branch 0 S + (1-β)*branch 1 S

def Near (P : Laws) (Q : Set Path → ℝ) (C c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ S : Set Path, |P N S-Q S| ≤ C*speed c N

def OriginTest (P : Laws) :=
  Tendsto (fun N => P N {nullPath}) atTop (𝓝 (mu 0))

variable {P : Laws} {s : ℕ → Finset α} {f : α → Path} {C c β : ℝ}

lemma count_nn (s : Finset α) {B : Type} (f : α → B) (S : Set B) :
    0 ≤ count s f S := sum_nonneg (fun _ _ => by split <;> norm_num)

lemma count_le (s : Finset α) {B : Type} (f : α → B) (S : Set B) :
    count s f S ≤ s.card := by
  refine le_trans (sum_le_sum (s:=s) (g:=fun _ => (1:ℝ)) (fun i _ => ?_)) ?_
  · split <;> norm_num
  simp

lemma count_mono (s : Finset α) {B : Type} (f : α → B) :
    Monotone (count s f) := by
  intro S T t
  apply sum_le_sum
  intro i _
  by_cases v : f i ∈ S
  · simp [v,t v]
  simp [v]
  split <;> norm_num

lemma near_limit {Q : Set Path → ℝ} (g : Near P Q C c) (hc : 0 < c) (S : Set Path) :
    Tendsto (fun n => P n S) atTop (𝓝 (Q S)) := by
  have z := ((speed_zero hc).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  rw [mul_zero] at z
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [g] with n e
  rw [Real.dist_eq]
  exact e S

theorem half (h : Near P (blend β) C c) (hc : 0 < c) (t : OriginTest P) :
    β = 1/2 :=
  identify (tendsto_nhds_unique (near_limit h hc {nullPath}) t)

theorem unmix (e : β = 1/2) (h : Near P (blend β) C c) : Near P markov C c := by
  have z : blend β = markov := by
    funext S
    rw [blend,e,←balanced S]
    ring
  rwa [z] at h

theorem project_close (h : Near (sample s f) markov C c) :
    Approx (project (sample s f)) C c := by
  filter_upwards [h] with N v
  refine ⟨fun U => div_nonneg (count_nn _ _ _) (Nat.cast_nonneg _),?_,?_⟩
  · intro S T a
    exact div_le_div_of_nonneg_right (count_mono _ _ (Set.preimage_mono a)) (Nat.cast_nonneg _)
  intro U
  rw [←marginal]
  exact v _

#print axioms half
#print axioms unmix
#print axioms project_close
end FourSelmer.Walk
