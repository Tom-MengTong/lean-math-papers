import Histogram
open Finset FourSelmer.Flip
noncomputable section
namespace FourSelmer.TestLaw
variable {A B : Type} [Fintype A] [Fintype B]

def testGap (a : A → ℝ) (r k : A → ℕ) (b : B → ℝ) (t : B → ℕ) (η : ℝ) : Prop :=
  ∀ F : ℕ → ℕ → ℂ, (∀ r n, ‖F r n‖ ≤ 1) →
    ‖(∑ i, (a i:ℂ)*F (r i) (2^(k i))) - ∑ i, (b i:ℂ)*model (t i) (F (t i))‖ ≤ η

theorem test_to_slice (m : ℕ) {a : A → ℝ} {r k : A → ℕ} {b : B → ℝ} {t : B → ℕ}
    {η : ℝ} (h : testGap a r k b t η) :
    let p := observed m a r k
    let u := slice m (expected m b t)
    Summable (fun j => |p j-u j|) ∧ ∑' j, |p j-u j| ≤ η := by
  let p := observed m a r k
  let u := slice m (expected m b t)
  let f (j : ℕ) := phase (p j-u j)
  have hf (j : ℕ) : ‖f j‖ ≤ 1 := by unfold f phase; split <;> simp
  have hv := h (orderTest m f) (order_bound m f hf)
  rw [empirical,predicted] at hv
  change ‖linearTest m p f - linearTest m u f‖ ≤ η at hv
  unfold f at hv
  rw [sign_test] at hv
  have he : HasSum (fun j => |p j-u j|) (∑ j ∈ range (2*m+1), |p j-u j|) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp at hj
    have ht (s : ℕ) : s+j ≠ 2*m := by omega
    simp [p,u,observed,slice,expected,ht]
  exact ⟨he.summable,he.tsum_eq.le.trans hv⟩

theorem transferred {m N : ℕ} {a : A → ℝ} {r k : A → ℕ} {b : B → ℝ} {t : B → ℕ}
    {g δ η : ℝ} (ht : testGap a r k b t η)
    (hn : 3 ≤ N) (hm : N ≤ 2*m) (hb : ∀ i, 0 ≤ b i) (hb' : ∑ i, b i ≤ 1)
    (hg : g ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ δ)
    (hl : ∀ j, j < N → |expected m b t j - g| ≤ δ)
    (h : η + sliceError m N δ < 2*g) :
    let p := observed m a r k
    let s := ∑' j, p j
    let ε := η + sliceError m N δ
    Summable p ∧ |s-2*g| ≤ ε ∧ 0 < s ∧
    Summable (fun j => |p j/s - mu j|) ∧
    ∑' j, |p j/s - mu j| ≤ 2*ε/(2*g-ε) := by
  have hw (j : ℕ) : expected m b t j ∈ Set.Icc (0:ℝ) 1 := by
    unfold expected
    refine ⟨sum_nonneg (fun i _ => ?_), le_trans (sum_le_sum (fun i _ => ?_)) hb'⟩
    · split <;> simp [hb]
    · split <;> simp [hb]
  obtain ⟨hs,he⟩ := test_to_slice m ht
  exact prescribed_order hn hm hw hg hd hl hs he h
#print axioms transferred
end FourSelmer.TestLaw
