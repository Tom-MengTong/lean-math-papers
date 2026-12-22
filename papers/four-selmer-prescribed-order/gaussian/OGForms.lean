import NDLocal
import OGFull
open Real Finset Filter FourSelmer.Flip FourSelmer.Fibers FourSelmer.Sample
open FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.Central

variable {X d κ : ℝ} {h : ℕ}

def precision (d : ℝ) := (exponent d:ℝ)

lemma precision_nn (d : ℝ) : 0 ≤ precision d := Nat.cast_nonneg _

lemma precision_cost (H : Comparable h X) (hd : 0 ≤ d) :
    13 * saving h (goal (precision d)) ≤ 1/(log X)^d := by
  have a : exponent d + 1 ≤ goal (precision d) := by
    have u : exponent d ≤ ⌈precision d ^ 2⌉₊ := by
      rw [precision,←Nat.cast_pow,Nat.ceil_natCast]
      exact Nat.le_self_pow (by decide) _
    unfold goal index
    omega
  have v := H.log_pos
  refine (mul_le_mul_of_nonneg_left (saving_down H.pos a) (by norm_num : (0:ℝ) ≤ 13)).trans ?_
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) (H.cover hd))
  change _ ≤ saving h (exponent d)
  rw [←saving_succ H.pos (exponent d),mul_comm (13:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show 13 ≤ h by have := H.big;omega)) (saving_pos H.pos _).le

structure Regime (d X : ℝ) (h : ℕ) : Prop where
  log_size : Comparable h X
  uniform : Good h (goal (precision d))

lemma regime (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (d : ℝ) :
    ∀ᶠ X in atTop, Regime d X (height κ X) := by
  filter_upwards [compatible hk hu,(height_tends hk).eventually (single (goal (precision d)))]
    with X c e
  exact ⟨c,e⟩

variable {J : Type} {S : Finset J} {x : J → Row} {t : J → ℕ}

def Corollary (d X : ℝ) (h : ℕ) (S : Finset J) (x : J → Row) : Prop :=
  |population h (Fibers.mass S) (fun i => x i.val) - rho/2| ≤ 1/(log X)^d

theorem on_sample (hd : 0 ≤ d) (G : Regime d X h)
    (W : LocalLaw (precision d) h S x t) : Corollary d X h S x :=
  (big_sha G.log_size.pos G.uniform (fun i => W.actual _ i.property)
    (fun i => by unfold Fibers.mass;positivity) (normalized W.card) (fun i => W.positive _ i.property)
    W.tests W.tails).trans (precision_cost G.log_size hd)

#print axioms on_sample
end FourSelmer.Central
