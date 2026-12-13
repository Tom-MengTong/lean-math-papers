import PrimeGaps07998.FrozenGate

/-! Partition the free slot into integer intervals, independently of the two product thresholds. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

def Connected (S : Finset ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ i, a ≤ i → i ≤ b → i ∈ S

theorem cc_Icc (a b : ℕ) : Connected (Icc a b) :=
  fun _ hu _ hv _ hi hj => mem_Icc.mpr ⟨(mem_Icc.mp hu).1.trans hi,hj.trans (mem_Icc.mp hv).2⟩

theorem Connected.interval {S : Finset ℕ} (h : Connected S) (hs : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, S = Icc a b := by
  refine ⟨_,S.min'_mem hs,_,S.max'_mem hs,?_⟩
  ext i
  rw [mem_Icc]
  exact ⟨fun hi => ⟨min'_le _ _ hi,le_max' _ _ hi⟩,
    fun hi => h _ (S.min'_mem hs) _ (S.max'_mem hs) i hi.1 hi.2⟩

theorem Connected.fiber {S : Finset ℕ} (h : Connected S) {j : ℕ → ℕ}
    (hj : Monotone j) (i : ℕ) : Connected (S.filter (fun m => j m = i)) := by
  intro a ha b hb k hk hk'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨h _ h₁ _ h₃ _ hk hk',le_antisymm ((hj hk').trans_eq h₄)
    (h₂.symm.trans_le (hj hk))⟩

def tick (L N : ℝ) (m : ℕ) := ⌊((m:ℝ)-N)/(N * thin L)⌋₊
def start (L N : ℝ) (i : ℕ) := ⌈N + i*(N * thin L)⌉₊
def pin (L N : ℝ) (m : ℕ) := start L N (tick L N m)
def ticks (L : ℝ) := range (⌊p L ρ⌋₊+1)

variable {L c C N : ℝ} {m : ℕ}

theorem tick_mono (L : ℝ) (hn : 0 < N) : Monotone (tick L N) :=
  fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right
    (sub_le_sub (Nat.cast_le.mpr h) le_rfl) (mul_nonneg hn.le (tp L).le))

theorem tick_mem (L : ℝ) (hn : 0 < N) (hu : (m:ℝ) ≤ 2*N) :
    tick L N m ∈ ticks L := by
  have ht := tp L
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.floor_mono
  rw [div_le_iff₀ (by positivity),mul_left_comm,thin,pmul,add_neg_cancel,p,zero_mul,exp_zero]
  linarith

theorem ticks_card (h : Ample L c C) : ((ticks L).card:ℝ) ≤ 2*p L ρ := by
  rw [ticks,card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (pos L ρ).le,pone h.lp.le rho_pos.le]

theorem pin_range (L : ℝ) (hn : 0 < N) (hm : N ≤ m) :
    pin L N m ≤ m ∧ (m:ℝ) ≤ pin L N m*(1+thin L) := by
  have ht := tp L
  have hv : 0 < N * thin L := mul_pos hn ht
  have hh := (le_div_iff₀ hv).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hm) hv.le))
  have hu := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one (((m:ℝ)-N)/(N*thin L)))
  have hs : N + tick L N m * (N*thin L) ≤ pin L N m := Nat.le_ceil _
  have hp : N ≤ pin L N m := (le_add_of_nonneg_right (by positivity)).trans hs
  constructor
  · apply Nat.ceil_le.mpr
    unfold tick
    linarith
  · unfold tick at hs
    linarith only [hu,hs,mul_le_mul_of_nonneg_right hp ht.le]

end PrimeGaps.HB
