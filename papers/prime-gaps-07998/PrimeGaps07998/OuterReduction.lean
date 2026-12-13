import PrimeGaps07998.SiftedRemainder
import PrimeGaps07998.ShortPrimes
import PrimeGaps07998.Subpower

/-!
# Separating the classical sieve input

The only unproved input to this route is a bound for sifted finite
sets of positive integers, with a discrepancy test for all bounded
two-factor weights. In particular the estimate of that discrepancy on
the actual interval is NOT part of the assumption.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Upper
open Finset Filter Real

def sifts (L : ℝ) (n : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ n → exp (11/18*L) ≤ p

def sifted (S : Finset ℕ) (L : ℝ) : Finset ℕ := by
  classical
  exact S.filter (sifts L)

/-- A specialized combinatorial upper-sieve assertion at s = 2. No
primality claim about intervals occurs in this input. -/
def LinearSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
    ∀ S : Finset ℕ, 0 ∉ S → ∀ E : ℝ, 0 ≤ E → Controls S L E →
      ((sifted S L).card:ℝ) ≤ (18/11+ε)*exp L/L + H*E

def squareSet (L : ℝ) := support (exp L^2) (exp L^2+exp L)

theorem square_nonzero (L : ℝ) : 0 ∉ squareSet L := by simp [squareSet,support]

theorem slice_sifted {L : ℝ} (hl : 0 ≤ L) :
    Wings.slice (exp L^2) ⊆ sifted (squareSet L) L := by
  classical
  intro n hn
  obtain ⟨⟨hn₁,hn₂⟩,hprime⟩ := (Wings.mem_slice (by positivity) n).mp hn
  rw [sqrt_sq (exp_pos _).le] at hn₂
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hn₁,Nat.le_floor hn₂⟩,?_⟩
  intro p hp hpn
  have he := (hprime.eq_one_or_self_of_dvd p hpn).resolve_left hp.ne_one
  rw [he]
  refine le_trans ?_ hn₁.le
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith

theorem price_small {δ : ℝ} (hd : 0 < δ) (H : ℝ) :
    ∀ᶠ L : ℝ in atTop, H * expense L ≤ δ * exp L/L := by
  filter_upwards [power_absorb_log 5 (by norm_num : (0.9982:ℝ) < 1) hd
    (H * (25*Fejer.boundConstant))] with L h
  simpa only [expense,mul_assoc] using h

theorem on_square (hs : LinearSieve) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ((Wings.slice (exp L^2)).card:ℝ) ≤
      (18/11+ε)*exp L/L := by
  obtain ⟨H,_,hS⟩ := hs (ε/2) (half_pos he)
  filter_upwards [hS,price_small (half_pos he) H,eventually_ge_atTop (6:ℝ)] with L h hp hl
  have h0 : 0 ≤ L := by linarith
  have hc : 0 ≤ Fejer.boundConstant := le_trans (by norm_num) Fejer.constant_lower
  have ht := h _ (square_nonzero L) _ (show 0 ≤ expense L by unfold expense; positivity)
    (controls_square hl)
  refine (Nat.cast_le.mpr (card_le_card (slice_sifted h0))).trans (ht.trans ?_)
  exact (add_le_add_right hp _).trans_eq (by ring)

theorem short (hs : LinearSieve) : Wings.ShortPrimes := by
  intro δ hd
  have hev := ((tendsto_log_atTop.comp tendsto_sqrt_atTop).eventually
    (on_square hs (half_pos hd)))
  filter_upwards [hev,eventually_gt_atTop (0:ℝ)] with y h hy
  change ((Wings.slice (exp (log (√y))^2)).card:ℝ) ≤
    (18/11+δ/2)*exp (log (√y))/log (√y) at h
  rw [exp_log (sqrt_pos.mpr hy),sq_sqrt hy.le,log_sqrt hy.le,Wings.slice_card] at h
  exact h.trans_eq (by ring)

end PrimeGaps.Upper
