import PrimeGaps07998.RosserMain

/-! The odd cutoff controls *every* prefix. This includes the even
positions where the weight itself imposes no new test. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Height
open Radical Finset

theorem cost_mono : Monotone cost := by
  intro p q hp
  apply mul_le_mul_of_nonneg_left _ v_pos.le
  have h : small (p-1) ⊆ small (q-1) := by
    intro i hi
    rw [Rosser.mem_small] at hi ⊢
    exact ⟨hi.1,by omega⟩
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) fun _ hs _ =>
    (wt_pos ((primes _).sub (mem_powerset.mp hs))).le

theorem level_mono : Monotone level :=
  fun _ _ hs => sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (cost_pos _).le

theorem level_join {P Q : Finset ℕ} (hd : Disjoint P Q) : level (P ∪ Q) = level P + level Q :=
  sum_union hd

end PrimeGaps.Height

namespace PrimeGaps.Rosser
open Height Finset
variable {p q : ℕ} {P : Finset ℕ} {X : ℝ}

theorem mem_before : q ∈ before P p ↔ q ∈ P ∧ p < q := mem_filter

theorem not_before (p : ℕ) (P : Finset ℕ) : p ∉ before P p := by simp [before]

theorem before_sub (p : ℕ) (P : Finset ℕ) : before P p ⊆ P := filter_subset _ _

theorem before_antitone (P : Finset ℕ) : Antitone (before P) :=
  fun _ _ h _ hi => mem_before.mpr ⟨(mem_before.mp hi).1,h.trans_lt (mem_before.mp hi).2⟩

theorem before_min (hp : p ∈ P) (hl : ∀ q ∈ P, p ≤ q) : P = insert p (before P p) := by
  ext q
  rw [mem_insert,mem_before]
  have := fun h : q ∈ P => hl q h
  grind

theorem last_price (hp : p ∈ P) (hl : ∀ q ∈ P, p ≤ q) :
    level P = level (before P p) + Height.cost p := by
  calc
    _ = level (insert p (before P p)) := congrArg level (before_min hp hl)
    _ = _ := (sum_insert (f:=Height.cost) (not_before p P)).trans (add_comm _ _)

theorem previous (hq : q ∈ before P p) (hl : ∀ r ∈ before P p, q ≤ r) :
    before P p = insert q (before P q) := by
  have ht := before_min hq hl
  have hh : before (before P p) q = before P q := by
    obtain ⟨_,hh⟩ := mem_before.mp hq
    ext r
    simp only [mem_before]
    grind
  rwa [hh] at ht

theorem prefix_bound (h : Good true X P) (hp : p ∈ P) :
    level (before P p) + 2*Height.cost p ≤ X := by
  by_cases he : (before P p).card % 2 = 0
  · have hu := h p hp (by simp [turn,he])
    unfold Envelope.cutoff at hu
    linarith only [hu,cost_pos p]
  · have hn : (before P p).Nonempty := card_pos.mp (by omega)
    let q := (before P p).min' hn
    have hq : q ∈ before P p := min'_mem _ _
    have e := previous hq (fun _ hr => min'_le _ _ hr)
    have hc := congrArg card e
    rw [card_insert_of_notMem (not_before q P)] at hc
    have ht : (before P q).card % 2 = 0 := by omega
    have hu := h q (mem_before.mp hq).1 (by simp [turn,ht])
    have hk := cost_mono (mem_before.mp hq).2.le
    have hz : level (before P p) = Height.cost q + level (before P q) := by
      rw [e]; exact sum_insert (not_before q P)
    unfold Envelope.cutoff at hu
    linarith only [hu,hk,hz,cost_pos q]

theorem level_good (hx : 0 ≤ X) (h : Good true X P) : level P ≤ X := by
  rcases P.eq_empty_or_nonempty with rfl|hn
  · simpa [level] using hx
  · have hp := min'_mem P hn
    rw [last_price hp (fun _ ht => min'_le _ _ ht)]
    linarith only [prefix_bound h hp,cost_pos (P.min' hn)]

end PrimeGaps.Rosser
