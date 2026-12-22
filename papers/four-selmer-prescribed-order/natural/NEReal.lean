import NEFloor

/-! Comparison at real bounds, uniformly in the two integer sampling
conventions. The right sides are evaluated at H itself. -/
open Filter FourSelmer.Natural FourSelmer.Gaussian FourSelmer.Twist
open FourSelmer.Sample FourSelmer.Walk FourSelmer.Sieve FourSelmer.Compare
noncomputable section
namespace FourSelmer.Smith
local notation "q" => ((2:ℝ)⁻¹)
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

def V (sf : Bool) (H : ℝ) (m : ℕ) {I : Type} [Fintype I] (a : I → ℝ) (x : I → Row) :=
  variation (whole (members W) sf ⌊H⌋₊ m) (sparseType m a x)

def err (c H : ℝ) (m : ℕ) := 16*risk m (cost W*speed c H)

def gap (c H A : ℝ) (h m : ℕ) := 48*tiny m + err W c H m + 2*cap A*scale h

structure Order (c H : ℝ) (sf : Bool) (m : ℕ) : Prop where
  occurs : (draws (members W) sf ⌊H⌋₊ m).Nonempty
  types : ∀ d ∈ draws (members W) sf ⌊H⌋₊ m, ∃! k,
    k ≤ m ∧ Nonempty (((members W) d).S₄ ≃+ GroupType.shape (2+2*k) (m-k))
  estimate : variation (groupLaw (members W) sf ⌊H⌋₊ m) (predict m) ≤ err W c H m
  elementary : q^(m^2)/64 ≤ elementaryRate (members W) sf ⌊H⌋₊ m ∧
    elementaryRate (members W) sf ⌊H⌋₊ m ≤ 17*q^(m^2)
  relative : |elementaryRate (members W) sf ⌊H⌋₊ m / predict m {m}-1| ≤
    512*cost W*speed (c/2) H
  profile : 2 ≤ m → q^m/160 ≤ variation (groupLaw (members W) sf ⌊H⌋₊ m) limitLaw ∧
    variation (groupLaw (members W) sf ⌊H⌋₊ m) limitLaw ≤ 129*q^m
  comparison : 10 ≤ m →
    ∀ {I : Type} [Fintype I] {a : I → ℝ} {x : I → Row} {A z : ℝ} {h : ℕ},
      (∀ i, 0 ≤ a i) → Result A h m a x z →
        0 ≤ 1-V W sf H m a x ∧ 1-V W sf H m a x ≤ gap W c H A h m

omit [W.IsElliptic] in
lemma cost_nn : 0 ≤ cost W := add_nonneg (Change.loss_pos _).le (by norm_num)

variable {W} {c H : ℝ} {m : ℕ} {sf : Bool}

omit [W.IsElliptic] in
theorem rounded_order (p : 0<c) (r : Rounded H)
    (e : Outcome (members W) sf ⌊H⌋₊ m (cost W) c) : Order W (c/2) H sf m := by
  have q' := cost_nn W
  have g : 16*risk m (cost W*speed c ⌊H⌋₊) ≤ err W (c/2) H m := by
    unfold err risk
    gcongr
    exact r.speed_le p
  refine ⟨e.occurs,e.types,e.estimate.trans g,e.elementary,
    e.relative.trans (mul_le_mul_of_nonneg_left (r.speed_le (half_pos p)) (by positivity)),
    e.profile,?_⟩
  intro k I _ a x A z h n t
  have b := e.comparison k n t
  exact ⟨b.1,b.2.trans (add_le_add (add_le_add le_rfl g) le_rfl)⟩

structure Conclusion (W : WeierstrassCurve ℚ) [W.IsElliptic] (c : ℝ) : Prop where
  pos : 0<c
  window : 0 < delta c ∧ delta c ^ 2 * Real.log 2 < c/4
  all : ∀ᶠ H : ℝ in atTop, ∀ sf : Bool,
    (∀ U : Set Path,
      |sample (points sf) (paths W) ⌊H⌋₊ U - markov U| ≤ cost W * speed c H) ∧
    ∀ m, allowed c H m → Order W c H sf m
  separated : ∀ {A ε : ℝ}, 0 ≤ A → 0 < ε → ∃ L : ℕ,
    ∀ (Y : ℝ) (h : ℕ), L ≤ Y → L ≤ h → ∀ b : Bool, ∀ n,
      allowed c Y n → centralOrder A h n →
      ∀ {I : Type} [Fintype I] {a : I → ℝ} {x : I → Row} {z : ℝ},
      (∀ i, 0 ≤ a i) → Result A h n a x z →
      0 ≤ 1 - V W b Y n a x ∧ 1 - V W b Y n a x < ε

theorem Statement.real (s : Statement W c) : Conclusion W (c/2) := by
  refine ⟨half_pos s.pos,delta_window (half_pos s.pos),?_,?_⟩
  · filter_upwards [rounded,tendsto_nat_floor_atTop.eventually s.all] with Y r e b
    refine ⟨fun U => ((e b).1 U).trans
      (mul_le_mul_of_nonneg_left (r.speed_le s.pos) (cost_nn W)),fun n v => ?_⟩
    exact rounded_order s.pos r ((e b).2 n (r.window s.pos v))
  intro A ε u v
  obtain ⟨L,d⟩ := s.separated u v
  obtain ⟨K,t⟩ := (eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop
      (eventually_atTop.1 rounded).choose)))
  refine ⟨max L K,fun Y h y n b m w g => ?_⟩
  have a : Rounded Y := (eventually_atTop.1 rounded).choose_spec Y
    ((t _ (le_max_right L _)).trans y)
  have l : L ≤ ⌊Y⌋₊ := (Nat.le_floor_iff (zero_le_one.trans a.real.base.le)).mpr
    ((Nat.cast_le.mpr (le_max_left L K)).trans y)
  intro I _ al x z ha R
  exact d _ _ l (le_trans (le_max_left _ _) n) b m (a.window s.pos w) g ha R

theorem natural (h : Good W) (s : Inputs W) : ∃ c, Conclusion W c := by
  obtain ⟨c,e⟩ := integer W h s
  exact ⟨_,e.real⟩

#print axioms natural
end FourSelmer.Smith
