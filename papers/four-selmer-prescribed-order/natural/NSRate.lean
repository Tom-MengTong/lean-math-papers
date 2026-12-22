import NSSharp
import NSRange

/-! Even allowing for the change of measure to the arithmetic data,
the TV rate for the limiting profile is of exact order 2^(-m). -/
open Filter Topology
noncomputable section
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

variable {Q : Measure} {m : ℕ} {e : ℝ}

lemma finite_loss (H : OrderLaw Q m e) (h : risk m e ≤ q^(m^2)/1024) (u : 2 ≤ m)
    (S : Set ℕ) : |conditional Q m S-predict m S| ≤ q^m/256 := by
  have a : m+2 ≤ m^2 := by nlinarith
  have l := pow_le_pow_of_le_one (by norm_num : 0 ≤ q) (by norm_num) a
  rw [pow_add] at l
  linarith only [H.estimate S,l,h]

theorem rate_bounds (H : OrderLaw Q m e) (h : risk m e ≤ q^(m^2)/1024) (u : 2 ≤ m) :
    q^m/160 ≤ variation (conditional Q m) limitLaw ∧
    variation (conditional Q m) limitLaw ≤ 129*q^m := by
  have b (S : Set ℕ) : |conditional Q m S-limitLaw S| ≤ 129*q^m := by
    refine ((abs_sub_le _ _ _).trans (add_le_add (finite_loss H h u S) (not_far m S))).trans ?_
    linarith only [show 0 ≤ q^m by positivity]
  refine ⟨?_, variation_le b⟩
  have a (S : Set ℕ) : |predict m S-limitLaw S| ≤ q^m/256 + variation (conditional Q m) limitLaw :=
    (abs_sub_le _ _ _).trans (add_le_add (by rw [abs_sub_comm];exact finite_loss H h u S)
      (event_le b S))
  linarith only [lower_error (by omega : 1 ≤ m) (a {0}) (a {1}),
    show 0 ≤ q^m by positivity]

variable {P : ℕ → Measure} {C c : ℝ}

theorem profile_rate (hc : 0 < c) (hC : 0 ≤ C) (H : Approx P C c) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, allowed c N m → 2 ≤ m →
      q^m/160 ≤ variation (conditional (P N) m) limitLaw ∧
      variation (conditional (P N) m) limitLaw ≤ 129*q^m := by
  filter_upwards [growing hc hC H,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (safe hc hC)]
    with N w f m l hm
  exact rate_bounds (w _ l).1 (f _ l) hm

theorem profile_limit (hc : 0 < c) (hC : 0 ≤ C) (H : Approx P C c)
    {k : ℕ → ℕ} (g : ∀ᶠ N : ℕ in atTop, allowed c N (k N)) (t : Tendsto k atTop atTop) :
    Tendsto (fun N => variation (conditional (P N) (k N)) limitLaw) atTop (𝓝 0) := by
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ q)
    (by norm_num : q < 1)).comp t
  have u := v.const_mul 129
  rw [mul_zero] at u
  have e := t.eventually (eventually_ge_atTop 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · filter_upwards [profile_rate hc hC H,g,e] with N w l p
    exact le_trans (by positivity : 0 ≤ q^(k N)/160) (w _ l p).1
  · filter_upwards [profile_rate hc hC H,g,e] with N w l p
    exact (w _ l p).2

#print axioms rate_bounds
#print axioms profile_rate
#print axioms profile_limit
end FourSelmer.Natural
