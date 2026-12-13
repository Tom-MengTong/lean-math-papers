import PrimeGaps07998.SplitScales

/-! Two arbitrary signs on labeled factor groups. Compression preserves all factorizations, including repeated primes. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Masks

theorem pair_collect {α β : Type} {R : Finset α} {S : Finset β}
    {j : α → ℕ} {k : β → ℕ} {X Y : Finset ℕ} (hj : ∀ a ∈ R, j a ∈ X)
    (hk : ∀ b ∈ S, k b ∈ Y) (u : α → ℝ) (v : β → ℝ) (F : ℕ → ℕ → ℝ) :
    Masks.pair R S (fun a b => F (j a) (k b)) u v =
      ∑ n ∈ X, ∑ m ∈ Y, collect R j u n * collect S k v m * F n m := by
  calc
    _ = ∑ a ∈ R, u a * (∑ b ∈ S, v b * F (j a) (k b)) := by
      simp only [Masks.pair,mul_sum,mul_assoc]
    _ = ∑ n ∈ X, collect R j u n * (∑ b ∈ S, v b * F n (k b)) :=
      HB.reindex hj u (fun n => ∑ b ∈ S, v b * F n (k b))
    _ = _ := by
      refine sum_congr rfl fun n _ => ?_
      rw [HB.reindex hk v (F n),mul_sum]
      exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {L c C y z x r : ℝ} {A : Sets ι} {I : Finset ι}

theorem normalized_collect (h : Ample L c C) (hd : Fintype.card ι ≤ 16) (ha : Positive A)
    {u : Tuple ι → ℝ} (hu : ∀ v, |u v| ≤ 1) (I : Finset ι) (hx : x ≤ 1) :
    ∀ n ∈ domain L x, |collect (grid A I) (prodAt I) u n| ≤ B L^16 := by
  intro n hn
  have ht := (domain_cap h hx hn).trans (pmono h.lp.le (by norm_num : (2:ℝ) ≤ 4))
  exact (collect_le (fun v _ => hu v) zero_le_one (h.fiber hd ha I ht)).trans_eq (mul_one _)

theorem SplitScale.xu (g : SplitScale x r) : x ≤ 1 := by
  have := g.x1;unfold Grouping.α at this;linarith
theorem SplitScale.ru (g : SplitScale x r) : r ≤ 1 := by
  have := g.rx;unfold Grouping.α at this;linarith [g.xp]

theorem on_labels (h : Ample L c C) (e : Fejer.Ends L y z) (g : SplitScale x r)
    (hd : Fintype.card ι ≤ 16) (ha : Positive A)
    (ha' : ∀ u ∈ grid A I, prodAt I u ∈ domain L x)
    (hb' : ∀ v ∈ grid A Iᶜ, prodAt Iᶜ v ∈ domain L r) :
    Bound (grid A I) (grid A Iᶜ) (fun u v => kernel y z (prodAt I u) (prodAt Iᶜ v))
      (B L^38*goal L) := by
  intro u v hu hv
  rw [pair_collect ha' hb' u v (kernel y z)]
  exact split_real g h e (normalized_collect h hd ha hu I g.xu)
    (normalized_collect h hd ha hv Iᶜ g.ru)

end PrimeGaps.HB
