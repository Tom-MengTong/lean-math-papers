import PrimeGaps07998.TupleSum

/-! Count labeled decompositions without assuming that the product is squarefree or its representation unique. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L c C : ℝ} {I : Finset ι}
  {A : Sets ι} {x : Tuple ι} {n : ℕ} {f : Weights ι}

theorem Positive.pos_grid (ha : Positive A) (hx : x ∈ grid A I) (i : ι) : 0 < x i := by
  by_cases hi : i ∈ I
  · exact ha i _ ((mem_grid.mp hx).1 i hi)
  · rw [(mem_grid.mp hx).2 i hi];exact zero_lt_one

theorem Positive.prod_grid (ha : Positive A) (hx : x ∈ grid A I) (G : Finset ι) :
    0 < prodAt G x := prod_pos fun i _ => ha.pos_grid hx i

def Small (L : ℝ) (A : Sets ι) (f : Weights ι) :=
  ∀ i, ∀ n ∈ A i, |f i n| ≤ B L

theorem Small.wt (hf : Small L A f) (h : Ample L c C)
    (hd : Fintype.card ι ≤ 16) (hx : x ∈ grid A I) : |wtAt I f x| ≤ B L^16 := by
  unfold wtAt
  rw [Finset.abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi =>
    hf i _ ((mem_grid.mp hx).1 i hi))).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ h.one ((card_le_univ _).trans hd)

theorem Ample.multiplicity (h : Ample L c C) {S : Finset (Tuple ι)}
    (hd : Fintype.card ι ≤ 16) (hn : (n:ℝ) ≤ p L 4)
    (hs : ∀ x ∈ S, prodAt univ x = n ∧ 0 < n) :
    (S.card:ℝ) ≤ B L^16 := by
  have hi : S ⊆ Fintype.piFinset (fun _ : ι => n.divisors) := by
    intro x hx
    obtain ⟨he,hp⟩ := hs x hx
    refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_,hp.ne'⟩
    rw [← he]
    exact dvd_prod_of_mem x (mem_univ i)
  refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) (h.tau hn) _).trans (pow_le_pow_right₀ h.one hd)

theorem Ample.fiber (h : Ample L c C) (hd : Fintype.card ι ≤ 16)
    (ha : Positive A) (I : Finset ι) (hn : (n:ℝ) ≤ p L 4) :
    (((grid A I).filter (fun x => prodAt I x = n)).card:ℝ) ≤ B L^16 := by
  apply h.multiplicity hd hn
  intro x hx
  obtain ⟨hu,he⟩ := mem_filter.mp hx
  exact ⟨(prod_full hu).trans he,he ▸ ha.prod_grid hu I⟩

end PrimeGaps.HB
