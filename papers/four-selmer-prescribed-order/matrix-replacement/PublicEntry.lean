import PublicTags
import PublicExpose
import PublicControl

/-! The ordered replacement with arbitrary public tests and one common
weight on the sampled primes. No deletion or mixed-rank cost occurs. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Sample FourSelmer.NormGrid
namespace FourSelmer.Chart.Observe
noncomputable section

def comparison {n : ℕ} (P Q : Finset ℕ) (l k : ℤ) (G : List ℕ → Finset ℕ)
    (D : Data n) (t : ℕ → ℕ) (E : ℝ) : Prop :=
  ∀ u : Test n, bounded u → ∀ c : ℕ → ℂ, (∀ p ∈ P, ‖c p‖ ≤ 1) →
    (∑ m ∈ tuples n Q, ‖∑ p ∈ G m, c p * gap u l k m (t p) p (D m p)‖) /
      (count n Q * (P.card:ℝ)) ≤ E

theorem by_entries {both : Prop} {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (surf : both → Quad.Estimate A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      ∀ (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ),
      (∀ m ∈ tuples (n+1) Q, G m ⊆ P) → Entries both P Q G D t h l k →
      comparison P Q l k G D t (C/(log X)^r) := by
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  obtain ⟨C,hC,H⟩ := tagged_replacement hb hk hu hA r
  refine ⟨C,hC,?_⟩
  have a := classes_allowed (M:=M) (dvd_mul_right _ _) B
  filter_upwards [H,range_eventually hk hu hA,scale_of_window a hk hu,
    Box.law hk hu (zero_lt_one.trans_le hA)] with X H z S law
  intro h Q n hn P l k ha u low G D t sub e φ hφ c hc
  have d := scope z ha u low (Q:=Q) rfl
  have hy := le_mul_of_one_le_left (zero_le_one.trans S.large) hA
  have hp (i : Fin (n+1)) (v : Bits (Side (n+1))) (hv : v ≠ 0) :
      Tagged Q n h X (A*X) (fun m =>
        ‖direction G c (readout φ l k t D) (actual D) i v m‖) := by
    obtain ⟨a,E⟩ := e
    obtain ⟨K,R⟩ := E i v hv
    refine build_tags (C:=K) sub ?_ hφ hc
    intro y b hr
    obtain ⟨o,vis⟩ := expose (Stage.mk P Q G D t i v K y b) hn d hr (R y b hr)
    exact ⟨o.s.trace,o.s.compatible o.sub o.cover o.eval o.det,vis,
      controls o z ha hb u rfl surf S z.hh hy law⟩
  have h0 := H n hn (Side (n+1)) (by simp [Side]; omega) P l k ha G c
    (readout φ l k t D) (actual D) hp
  simpa only [Replace.discrepancy,readout,actual,recover] using h0

#print axioms by_entries
end
end FourSelmer.Chart.Observe
