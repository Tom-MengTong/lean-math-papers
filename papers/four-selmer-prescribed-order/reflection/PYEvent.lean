import PYDensity
import PYOrigin

/-! Observe the parity of the first coordinate. This detects the
mixture weight even if the analytic input and the arithmetic proof
of balance use different auxiliary levels. -/
noncomputable section
open Finset Filter Topology FourSelmer.Walk FourSelmer.Flip
open FourSelmer.Sieve FourSelmer.Change
open scoped Classical
namespace FourSelmer.Reflection

def evenEvent : Set Path := {w | w 0 % 2 = 0}

lemma even_left : branch 0 evenEvent = 1 := by
  rw [branch,event,←(full_mass (parity_nonneg 0) (parity_mass 0)).tsum_eq]
  refine tsum_congr (fun w => ?_)
  by_cases h : w 0 % 2 = 0
  · exact Set.indicator_of_mem (s:=evenEvent) h _
  rw [Set.indicator_of_notMem (s:=evenEvent) h,firstMass]
  simp [parityLaw,h]

lemma even_right : branch 1 evenEvent = 0 := by
  rw [branch,event]
  have z : (∑' _w : Path, (0:ℝ)) = 0 := by simp
  refine Eq.trans ?_ z
  apply tsum_congr
  intro w
  by_cases h : w 0 % 2 = 0
  · rw [Set.indicator_of_mem (s:=evenEvent) h,firstMass]
    simp [parityLaw,h]
  exact Set.indicator_of_notMem (s:=evenEvent) h _

lemma sample_parity (g : ℤ → Path) (sf : Bool) (H : ℕ) :
    sample (points sf) g H evenEvent =
      ((evens g sf H).card:ℝ)/(points sf H).card := by
  have e (d : ℤ) : g d ∈ evenEvent ↔ (g d 0 : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    rfl
  unfold sample Walk.count evens
  congr 1
  simp_rw [e]
  rw [←sum_filter]
  simp

variable {g : ℤ → Path} {A B : ℕ} {c : ℝ} {b : Parity}

theorem identify (l : Level A) (r : Reverses A g) (w : TwistInvariant g)
    (L : Level B) (desc : ∀ k, k ≠ 0 → Antitone (g k)) (hc : 0 < c)
    (u : Conditional B b (g ∘ value) c) : ratio B b = 1/2 := by
  have t := near_limit (both L desc w u hc false) (half_pos (half_pos hc)) evenEvent
  rw [blend,even_left,even_right,mul_one,mul_zero,add_zero] at t
  simp only [sample_parity] at t
  exact tendsto_nhds_unique t (density l r w (fun _ => false))

#print axioms identify
end FourSelmer.Reflection
