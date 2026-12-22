import NPProject
import NSRange

/-! Local path input in Smith II, Theorem 2.14. The sum there is over
nonincreasing paths only. Here the target is its product of transitions;
we derive the event bound even on the larger ambient space of all paths. -/
open Real Filter Topology Finset FourSelmer.Flip FourSelmer.Natural
noncomputable section
open scoped Classical
namespace FourSelmer.Walk
variable {α : Type} {s : Finset α} {f : α → Path} {b : ℕ}

def l1 (s : Finset α) (f : α → Path) (b : ℕ) :=
  ∑' w : {w : Path // Antitone w},
    |empirical s f w.val - firstMass (parityLaw b) w.val|

theorem l1_eq (hf : ∀ i ∈ s, Antitone (f i)) :
    l1 s f b = ∑' w, |empirical s f w - firstMass (parityLaw b) w| := by
  unfold l1
  apply tsum_subtype_eq_of_support_subset (f:=fun w => |empirical s f w - firstMass (parityLaw b) w|) (s:={w : Path | Antitone w})
  intro w h
  change Antitone w
  change |empirical s f w - firstMass (parityLaw b) w| ≠ 0 at h
  by_contra u
  have p : product w = 0 := by by_contra g;exact u (support w g)
  have y : empirical s f w = 0 := by
    unfold empirical
    rw [sum_eq_zero (fun i hi => ?_),zero_div]
    have z : w ≠ f i := by intro r; rw [r] at u;exact u (hf i hi)
    exact ite_eq_right z
  exact h (by simp [firstMass,y,p])

lemma l1_summable (s : Finset α) (f : α → Path) (b : ℕ) :
    Summable (fun w => |empirical s f w - firstMass (parityLaw b) w|) :=
  ((empirical_sum s f).summable.sub
    (full_mass (parity_nonneg b) (parity_mass b)).summable).abs

theorem local_event (hf : ∀ i ∈ s, Antitone (f i)) (U : Set Path) :
    |count s f U / s.card - branch b U| ≤ l1 s f b := by
  rw [←count_event, l1_eq hf,branch]
  exact event_diff (empirical_sum s f).summable
    (full_mass (parity_nonneg b) (parity_mass b)).summable U

theorem local_count (hf : ∀ i ∈ s, Antitone (f i)) (U : Set Path) :
    |count s f U - s.card * branch b U| ≤ s.card * l1 s f b := by
  by_cases h : s.card=0
  · simp [card_eq_zero.mp h,count]
  have p : 0 < (s.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have v := mul_le_mul_of_nonneg_left (local_event (b:=b) hf U) p.le
  have t : (s.card:ℝ) * (count s f U / s.card - branch b U) =
      count s f U - s.card * branch b U := by
    rw [mul_sub,mul_div_cancel₀ _ p.ne']
  rw [←t,abs_mul,abs_of_pos p]
  exact v

def OnCell (s : ℕ → Finset α) (f : α → Path) (b : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ Y : ℕ in atTop, l1 (s Y) f b ≤ speed c Y

theorem on_cell {s : ℕ → Finset α} {c : ℝ} (h : OnCell s f b c)
    (hf : ∀ n, ∀ i ∈ s n, Antitone (f i)) :
    ∀ᶠ Y : ℕ in atTop, ∀ U,
      |count (s Y) f U - (s Y).card * branch b U| ≤ (s Y).card*speed c Y := by
  filter_upwards [h] with Y u S
  exact (local_count (hf Y) S).trans (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _))

#print axioms l1_eq
#print axioms on_cell
end FourSelmer.Walk
