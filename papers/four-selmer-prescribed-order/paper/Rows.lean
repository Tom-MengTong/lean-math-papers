import SpanProducts

/-! Transfer the factor estimate to an arbitrary injective family of rows.
The affine example n(p) = ell*p+k needs only positivity and ell ≠ 0
for injectivity. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

variable {S : Finset ℕ} {f : ℕ → ℕ} {Y M h : ℕ}

structure RowFamily (S : Finset ℕ) (f : ℕ → ℕ) (M Y : ℕ) : Prop where
  inj : Set.InjOn f S
  le : ∀ p ∈ S, f p ≤ Y
  sf : ∀ p ∈ S, Squarefree (f p)
  odd : ∀ p ∈ S, Odd (f p)
  fixed : ∀ p ∈ S, M.Coprime (f p)

theorem affine_inj (S : Finset ℕ) {ell k : ℤ} (he : ell ≠ 0)
    (hp : ∀ p ∈ S, 0 < ell*(p:ℤ)+k) :
    Set.InjOn (fun p : ℕ => (ell*(p:ℤ)+k).toNat) S := by
  intro p h q h' eq
  have h₁ := congrArg (fun n : ℕ => (n:ℤ)) eq
  dsimp only at h₁
  rw [Int.toNat_of_nonneg (hp p h).le,Int.toNat_of_nonneg (hp q h').le] at h₁
  exact Int.ofNat_injective (mul_left_cancel₀ he (add_right_cancel h₁))

def fails (S : Finset ℕ) (f : ℕ → ℕ) (l : List ℕ) : Finset ℕ := by
  classical
  exact S.filter fun p => (∀ q ∈ l, (f p).Coprime q) ∧ ¬ Spans (f p) l

def spanLoss (S : Finset ℕ) (f : ℕ → ℕ) (h : ℕ) (Q : Finset ℕ) :=
  ∑ l ∈ tuples (2*h) Q, ((fails S f l).card:ℝ)

theorem spanLoss_le (H : RowFamily S f M Y) (h : ℕ) (Q : Finset ℕ) :
    spanLoss S f h Q ≤ productLoss Q h M Y := by
  classical
  refine sum_le_sum fun l _ => Nat.cast_le.mpr ?_
  refine card_le_card_of_injOn f ?_ (H.inj.mono (filter_subset _ _))
  intro p hp
  obtain ⟨he,hc,hf⟩ := mem_filter.mp hp
  exact bad_of_failure Q (H.le p he) (H.sf p he) (H.odd p he) (H.fixed p he) hc hf

theorem span_negligible (weighted : WeightedBV) [NeZero M]
    {A : Finset (ZMod M)} (ha : Allowed A) (hne : A.Nonempty) (D r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ (Y : ℕ) (S : Finset ℕ) (f : ℕ → ℕ),
      RowFamily S f M Y → ((cutoff h)^(2*h))^2 ≤ (Y:ℝ) → Y ≤ 2^(D*h^2) →
      spanLoss S f h (window A h) * (h:ℝ)^r ≤
        C * Y * count (2*h) (window A h) := by
  obtain ⟨C,hC,H⟩ := loss_negligible weighted ha hne D r
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with h Hh
  intro Y S f HR hlo hhi
  exact (mul_le_mul_of_nonneg_right (spanLoss_le HR h (window A h))
    (by positivity)).trans (Hh Y hlo hhi)

#print axioms affine_inj
#print axioms span_negligible
end
end FourSelmer
