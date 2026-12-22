import NHMatrix

/-! Uniform arithmetic estimates for both statistics, with the same
constant and the same set of rows. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Pick FourSelmer.PrimeSample
noncomputable section
namespace FourSelmer.Completions
variable {B : Finset ℕ} {a b c : ℕ} {κ s : ℝ}

theorem uniform (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (a : ℕ)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    Uniform Simultaneous hb (control B a) κ s := by
  let A := control B a
  have hA := (show (1:ℝ) ≤ 4 by norm_num).trans (control_large B a)
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  obtain ⟨C,hC,H⟩ := matrix_uniform hb a hk hu s
  obtain ⟨D,_,J⟩ := law_uniform hb a hk hu s
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [H,J,range_eventually hk hu hA,eventually_gt_atTop (A*M),
    (height_tends hk).eventually (eventually_gt_atTop (0:ℕ)),
    eventually_gt_atTop (1:ℝ)] with X cf df w hx pos lx
  intro P l k r ν app
  let h := height κ X
  let Q := pool hb h
  have z : Scope P Q l k h := scope w r.affine r.supported r.low_p rfl
  have u : 0 ≤ (log X)^s := Real.rpow_nonneg (Real.log_pos lx).le s
  refine ⟨assemble pos ?_ (cf P l k r ν app) (div_le_div_of_nonneg_right (le_max_left C D) u),
    raise_error (weighted (df P l k r ν app)) (div_le_div_of_nonneg_right (le_max_right C D) u)⟩
  intro m p i
  exact row_size hb w z r.supported hx i.2.1 (r.low_p p i.2.1) (r.low_n p i.2.1) i.1 rfl

theorem fixed_estimates (f : FixedChoice a b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Simultaneous (PrimeSample.fixed a b c X) (pool (odd_support f.shift.odd) h) a b false h
        (C/(log X)^s) :=
  (uniform (odd_support f.shift.odd) a hk hu s).fixed f hc

theorem center_estimates (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, Center B k →
      let h := height κ k
      Simultaneous (PrimeSample.center B c k) (pool hb h) (-1) k true h (C/(log k)^s) :=
  (uniform hb 1 hk hu s).center hc

theorem powers_estimates (hb : Odd b) (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop,
      let k := b*2^v
      let h := height κ k
      Simultaneous (PrimeSample.center b.primeFactors c k) (pool (odd_support hb) h) (-1) k true h
        (C/(log k)^s) :=
  (uniform (odd_support hb) 1 hk hu s).powers hb hc

theorem gap_two_estimates (hc : c=3 ∨ c=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      Simultaneous (fixed 1 2 c X) (window (classes 8 ∅) h) 1 2 false h (C/(log X)^s) := by
  have a : ∀ (B : Finset ℕ) (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q), B = ∅ →
      ∀ h, pool hb h = window (classes 8 ∅) h := by
    rintro _ _ rfl h
    rfl
  simpa only [a _ (odd_support gap.shift.odd) Nat.primeFactors_one,Nat.cast_one,Nat.cast_ofNat] using fixed_estimates gap hc hk hu s

#print axioms fixed_estimates
#print axioms center_estimates
#print axioms powers_estimates
#print axioms gap_two_estimates
end FourSelmer.Completions
