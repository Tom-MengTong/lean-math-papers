import NRFree

/-! Large square parts cost at most a reciprocal fourth root. -/
open Finset Filter Real Topology FourSelmer.Sieve FourSelmer.Walk FourSelmer.Natural
noncomputable section
namespace FourSelmer.Change

variable {H u : ℕ} {C c : ℝ} {f : Signed → Path} {Q : Set Path → ℝ}

lemma as_count {s : ℕ → Finset Signed}
    (h : Near (sample s f) Q C c) :
    ∀ᶠ Y : ℕ in atTop, ∀ U,
      |Walk.count (s Y) f U - (s Y).card*Q U| ≤ (s Y).card * (C * speed c Y) := by
  filter_upwards [h] with Y v U
  by_cases e : (s Y).card = 0
  · simp [card_eq_zero.mp e,Walk.count]
  have p : 0 < ((s Y).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
  have w := v U
  rw [sample,div_sub' p.ne',abs_div,abs_of_pos p] at w
  rw [mul_comm ((s Y).card:ℝ) (C * speed c Y)]
  exact (div_le_iff₀ p).mp w

lemma trivial_error (s : Finset Signed) (f : Signed → Path) (U : Set Path)
    (q : Q U ∈ Set.Icc (0:ℝ) 1) :
    |Walk.count s f U - s.card * Q U| ≤ s.card := by
  have p := mul_nonneg (Nat.cast_nonneg s.card) q.1
  have r := mul_le_mul_of_nonneg_left q.2 (Nat.cast_nonneg s.card)
  exact abs_le.mpr ⟨by linarith [count_nn s f U],by linarith [count_le s f U]⟩

lemma quotient_size (H : ℕ) (p : 0 < u) :
    ((sfBox (H/u^2)).card:ℝ) ≤ 2*H * (1/(u:ℝ)^2) := by
  refine (size_sf _).2.trans ?_
  have g := (Sieve.round_div H (pow_pos p 2)).1
  rw [Nat.cast_pow] at g
  rw [mul_assoc,mul_one_div]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp g) (by norm_num)

def tailTerm (H u : ℕ) := if cut H < u then 1/(u:ℝ)^2 else 0

lemma tail_cost (R : Ready c H) :
    ∑ u ∈ box H.sqrt, tailTerm H u ≤ 2 * speed (c/2) H := by
  have h : (box H.sqrt).filter (fun u => cut H<u) = Icc (cut H+1) H.sqrt := by
    ext u
    rw [mem_filter,box_mem,mem_Icc]
    omega
  unfold tailTerm
  rw [←sum_filter,h]
  exact (tail_squares R.cp H.sqrt).trans R.last

theorem pieces (v : ∀ U, Q U ∈ Set.Icc (0:ℝ) 1)
    (h : Near (sample sfBox f) Q C c) (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, ∀ u ∈ box H.sqrt, ∀ U,
      |Walk.count (sfBox (H/u^2)) f U - (sfBox (H/u^2)).card * Q U| ≤
       (sfBox (H/u^2)).card * (C*speed (c/2) H) + 2*H*tailTerm H u := by
  obtain ⟨n,g⟩ := eventually_atTop.mp (as_count h)
  filter_upwards [ready hc,tends.eventually (eventually_ge_atTop n)] with H R hn u t U
  have p := (box_mem.mp t).1
  by_cases e : cut H < u
  · rw [tailTerm,ite_eq_left e]
    exact ((trivial_error _ f U (v U)).trans (quotient_size H p)).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC (exp_pos _).le)))
  rw [tailTerm,ite_eq_right e,mul_zero,add_zero]
  have s := small_div p (le_of_not_gt e)
  exact (g _ (hn.trans s) U).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (R.lift _ s) hC) (Nat.cast_nonneg _))

#print axioms pieces
#print axioms tail_cost
end FourSelmer.Change
