import PXMeasured
import PYDensity

/-! A direct estimate for the parity of the two-Selmer size, independent
of both distribution inputs on the natural twist side. -/
noncomputable section
open Filter Topology Real FourSelmer.Twist FourSelmer.Sieve
open scoped Classical
namespace FourSelmer.Signed
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

def count (sf : Bool) (H : ℕ) := ((points sf H).filter (fourPower W)).card

lemma count_eq (h : Full W) (sf : Bool) (H : ℕ) :
    count W sf H = (Reflection.evens (measured W) sf H).card := by
  unfold count Reflection.evens
  exact congrArg Finset.card (Finset.filter_congr (fun d _ => power_iff W h d))

theorem estimate (h : Full W) :
    ∃ C : ℝ, ∀ sf : Bool, ∀ H : ℕ,
    |2*(count W sf H:ℝ) - (points sf H).card| ≤
      C * √(H:ℝ) * (if sf then 1 else 1+log H) := by
  obtain ⟨B,L,_,r⟩ := reversing_level W h
  refine ⟨Reflection.costB B,fun sf H => ?_⟩
  rw [count_eq W h]
  exact Reflection.discrepancy L r (same_size W) sf H

theorem half_density (h : Full W) (sf : ℕ → Bool) :
    Tendsto (fun H : ℕ => (count W (sf H) H:ℝ)/(points (sf H) H).card)
      atTop (𝓝 (1/2)) := by
  obtain ⟨B,L,_,r⟩ := reversing_level W h
  simp only [count_eq W h]
  exact Reflection.density L r (same_size W) sf

#print axioms estimate
#print axioms half_density
end FourSelmer.Signed
