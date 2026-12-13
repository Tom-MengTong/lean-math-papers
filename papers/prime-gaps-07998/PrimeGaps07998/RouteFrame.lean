import PrimeGaps07998.TupleFrame

/-! Dispatch on the true joint exponent, including the high shell and wide tag. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Sets ι} {G : Finset ι} {f : Weights ι} {w : ι → ℝ}
  {L t c C d y z : ℝ} {x : Tuple ι}

open Grouping

theorem Lengths.route (l : Lengths L A w) (h : Ample L c C) (u : Profile L t A G f)
    (be : Regime L y z (exp (t*L))) (hx : x ∈ full A) (hcut : prodAt G x ≤ top L t y)
    (hw : ∑ i, w i = 1+d) (hd : -0.01 ≤ d) :
    ∃ r, d ≤ r ∧ r ≤ 0.20561 ∧ Route univ w d r := by
  have ht : t ≤ β := exponent_le h.lp be.dhigh
  have htop : (∑ i ∈ G, w i) ≤ 2-t+0.00000001 :=
    exponent_le h.lp ((l.block G x (fun i _ => mem_full.mp hx i)).1.trans
      ((Nat.cast_le.mpr hcut).trans ((top_le be).trans (h.shift
        (by unfold δ ρ α;linarith)))))
  have hs := sum_add_sum_compl G w
  have hq : d ≤ 1-t+(∑ i ∈ Gᶜ, w i)+0.00000001 := by linarith
  have hu := hq.trans (l.cap h u ht hx).2
  rcases le_or_gt d 0.1999995 with hl|hl
  · exact ⟨_,le_max_right (0.1:ℝ) d,max_le (by norm_num) hu,
      Grouping.low (fun i _ => l.nn i) hw hd hl⟩
  obtain ⟨i,j,hij,hg,g⟩ := l.shape h u hx
  rw [hg,sum_pair hij] at hq
  obtain ⟨hsrc,hi,hj,hk⟩ := g.high hl hq
  refine ⟨d,le_rfl,hu,Grouping.high (fun i _ => l.nn i) hw (by linarith) hu hsrc ?_ ?_⟩
  · rw [← sum_pair hij]
    apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => l.nn k)
    simpa only [insert_subset_iff,singleton_subset_iff,small,mem_filter,mem_univ,true_and]
      using And.intro hi hj
  · rcases hk with hi' | hj'
    · exact ⟨i,mem_univ _,hi'⟩
    · exact ⟨j,mem_univ _,hj'⟩

end PrimeGaps.HB
