import Affine
import MovingAssembly

/-! The replacement bound, conditional on pointwise decompositions
into cells. The constants and the threshold are independent of
the row weights, tests, bit arrays, and the decompositions. -/
open Finset Real Filter
namespace FourSelmer.Replace
noncomputable section

theorem uniform_replacement {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (r : ℕ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (ι : Type) [Fintype ι] [DecidableEq ι]
        (_ : Fintype.card ι ≤ 2*(n+1)) (S : Finset ℕ) (ell k : ℤ),
        AffineSample B S ell k A X →
        ∀ (G : List ℕ → Finset ℕ) (c : ℕ → ℂ)
          (φ : List ℕ → ℕ → ArrayBits (n+1) ι → ℂ)
          (x : List ℕ → ℕ → ArrayBits (n+1) ι),
        (∀ i a, a ≠ 0 →
          Decomposes Q n h X (A*X) (fun l => ‖direction G c φ x i a l‖)) →
        (∑ l ∈ tuples (n+1) Q, ‖discrepancy G c φ x l‖) /
          (count (n+1) Q * (S.card:ℝ)) ≤ logCost (A^2) (4/κ) r / (log X)^r := by
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  have d : 8 ∣ M := (modulus_conditions hb).2.1
  filter_upwards [(height_tends hk).eventually (paper_statistics d B),
    (height_tends hk).eventually (eventually_ge_atTop (100:ℕ)),
    eventually_gt_atTop (1:ℝ)] with X H hh hx
  intro h Q n hn ι _ _ hl S ell k hs G c φ x hf
  have ha : 0 < A := by linarith
  have hp : 0 < X := by linarith
  have he : 0 < (S.card:ℝ) := by
    by_contra! h
    have hs' := hs.size
    have hz := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,mul_zero] at hs'
    exact hp.not_ge hs'
  have h1 : 1 ≤ height κ X := by omega
  have hu' : κ ≤ 1/1000000 := by norm_num at hu ⊢; linarith
  have hw := height_bounds hk hx.le h1
  have hL : 1000000*(height κ X:ℝ)^2 ≤ log X := by
    linarith [hw.1,mul_le_mul_of_nonneg_right hu' (log_pos hx).le]
  have hsize : A*X ≤ A^2 * log X * (S.card:ℝ) := by
    exact (mul_le_mul_of_nonneg_left hs.size ha.le).trans_eq (by ring)
  apply normalized_bound (H.tuples _ hn.le).1 he (log_pos hx) hw.2
    (by positivity) (sq_nonneg A) hsize _ r
  exact cell_replacement H (window_high _ h1) hh hp hL (by positivity)
    hn.le hl G c φ x hf

#print axioms uniform_replacement
end
end FourSelmer.Replace
