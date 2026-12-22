import MatrixWeight
import TaggedBound

/-! End of §7 and first part of §8. Separate the arithmetic sign-sum
estimate from the pointwise matrix errors. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Fibers FourSelmer.Sample
noncomputable section
namespace FourSelmer.Chart

def charge (P Q : Finset ℕ) {n : ℕ} (G : List ℕ → Finset ℕ) (D : Data n) :=
  (∑ m ∈ tuples n Q, cost P G D m)/(count n Q * (P.card:ℝ))

def perDirection {n : ℕ} (P Q : Finset ℕ) (h : ℕ) (X Y : ℝ)
    (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ) :=
  ∀ u : Test, bounded u → ∀ c : ℕ → ℂ, (∀ p ∈ P, ‖c p‖ ≤ 1) →
    ∀ (i : Fin (n+1)) (a : Bits (Side (n+1))), a ≠ 0 →
      Tagged Q n h X Y (fun m =>
        ‖direction G c (readout t D u) (actual D) i a m‖)

theorem from_tuples {P Q : Finset ℕ} {n Z : ℕ} {G : List ℕ → Finset ℕ} {D : Data n}
    {t : ℕ → ℕ} {x : ℕ → ℕ → Row} {o : ℕ} {l k : ℤ}
    {A : ℝ} (hq : Pool Z Q) (hp : 0 < P.card) (hn : 0 < count n Q)
    (hm : Matches P Q G D t x o l k)
    (hr : ∀ u : Test, bounded u → ∀ c : ℕ → ℂ, (∀ p ∈ P, ‖c p‖ ≤ 1) →
      (∑ m ∈ tuples n Q, ‖Replace.discrepancy G c (readout t D u) (actual D) m‖) /
        (count n Q * (P.card:ℝ)) ≤ A) :
    labeledGap P (twists n Q) o l k t x
      ((A + charge P Q G D) * ((P.card:ℝ)*(twists n Q).card)) := by
  rw [show (A+charge P Q G D)*((P.card:ℝ)*(twists n Q).card) =
      ((twists n Q).card:ℝ) * ((A + charge P Q G D)*P.card) by ring]
  intro u hu
  apply ordered_to_twists hq
  intro c hc
  refine (sum_le_sum fun m h => retained hm hu hc h).trans ?_
  rw [sum_add_distrib,mul_left_comm (count n Q),←mul_assoc _ (count n Q)]
  have hx : 0 < count n Q * (P.card:ℝ) := by positivity
  rw [mul_assoc _ (count n Q)]
  apply (div_le_iff₀ hx).mp
  rw [add_div]
  exact add_le_add (hr u hu c hc) le_rfl

theorem weight_from_matrices {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X →
      ∀ (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ) (x : ℕ → ℕ → Row),
      Matches P Q G D t x 0 l k → perDirection P Q h X (A*X) G D t →
      labeledGap P (twists (n+1) Q) 0 l k t x
        ((C/(log X)^r + charge P Q G D) * ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  obtain ⟨C,hC,hr⟩ := tagged_replacement hb hk hu hA r
  refine ⟨C,hC,?_⟩
  filter_upwards [hr,(height_tends hk).eventually
    (paper_statistics (M:=M) (modulus_conditions hb).2.1 B),eventually_gt_atTop (0:ℝ)]
      with X H hs hx
  intro h Q n hn P l k ha G D t x hm hd
  have hp : 0 < P.card := by
    by_contra! he
    have hh := ha.size
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at hh
    exact hx.not_ge hh
  refine from_tuples hs.pool hp (hs.tuples _ hn.le).1 hm ?_
  intro u hf c hc
  exact H n hn (Side (n+1)) (by simp [Side]; omega) P l k ha G c
    (readout t D u) (actual D) (hd u hf c hc)

#print axioms from_tuples
#print axioms weight_from_matrices
end FourSelmer.Chart
