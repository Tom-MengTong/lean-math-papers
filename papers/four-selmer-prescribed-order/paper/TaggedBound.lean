import UniformReplacement
import AuxChoices

/-! A real logarithmic exponent and the explicit list of partition
tags. The tagged hypothesis has no bound on the number of pieces. -/
open Finset Real Filter
namespace FourSelmer.Replace
noncomputable section

def Tagged (Q : Finset ℕ) (n h : ℕ) (B Y : ℝ) (f : List ℕ → ℝ) : Prop :=
  ∃ (s : Finset (Tag (n+1) h)) (F : Tag (n+1) h → List ℕ → ℝ),
    (∀ l ∈ tuples (n+1) Q, f l ≤ ∑ i ∈ s, F i l) ∧
    ∀ i ∈ s, ∃ j : Fin (n+1), ∀ l ∈ tuples n Q,
      (∀ q ∈ Q, extendZero Q j (F i) l q ≤ 0) ∨
      ∃ t : Cell, t.Valid Q h B Y ∧ ∀ q ∈ Q, extendZero Q j (F i) l q ≤ t.cost q

theorem Tagged.to_decomposition {Q : Finset ℕ} {n h : ℕ} {B Y : ℝ} {f : List ℕ → ℝ}
    (hf : Tagged Q n h B Y f) (hn : n+1 ≤ 2*h) (hh : 4096 ≤ h) :
    Decomposes Q n h B Y f := by
  obtain ⟨s,F,hs,hf⟩ := hf
  refine ⟨_,s,F,?_,hs,hf⟩
  refine le_trans ?_ (tag_cost hn hh)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ s)) (by norm_num)

theorem tagged_replacement {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (D : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (ι : Type) [Fintype ι] [DecidableEq ι]
        (_ : Fintype.card ι ≤ 2*(n+1)) (S : Finset ℕ) (ell k : ℤ),
        AffineSample B S ell k A X →
        ∀ (G : List ℕ → Finset ℕ) (c : ℕ → ℂ)
          (φ : List ℕ → ℕ → ArrayBits (n+1) ι → ℂ)
          (x : List ℕ → ℕ → ArrayBits (n+1) ι),
        (∀ i a, a ≠ 0 →
          Tagged Q n h X (A*X) (fun l => ‖direction G c φ x i a l‖)) →
        (∑ l ∈ tuples (n+1) Q, ‖discrepancy G c φ x l‖) /
          (count (n+1) Q * (S.card:ℝ)) ≤ C / (log X)^D := by
  let r := ⌈D⌉₊
  let C := logCost (A^2) (4/κ) r
  have ha : 0 < A := by linarith
  have hc : 0 < C := by unfold C logCost; positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [uniform_replacement hb hk hu hA r,
    (height_tends hk).eventually (eventually_ge_atTop (4096:ℕ)),
    eventually_ge_atTop (exp 1)] with X H hh hx
  intro h Q n hn ι _ _ hl S ell k hs G c φ x hf
  have hL := (log_le_log (exp_pos 1) hx)
  rw [log_exp] at hL
  refine (H n hn ι hl S ell k hs G c φ x
    (fun i a hne => (hf i a hne).to_decomposition hn.le hh)).trans ?_
  have hpow : (log X)^D ≤ (log X)^r := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hL (Nat.le_ceil D)
  exact div_le_div_of_nonneg_left hc.le (rpow_pos_of_pos (by linarith) _) hpow

#print axioms Tagged.to_decomposition
#print axioms tagged_replacement
end
end FourSelmer.Replace
