import PrimeGaps07998.RouteFrame

/-! The alternative given by the exponent partition is consumed on precisely its original labeled tuple. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Sets ι} {G : Finset ι} {f : Weights ι} {w : ι → ℝ}
  {L t c C d y z : ℝ} {x : Tuple ι}

open Grouping

theorem Lengths.domain (l : Lengths L A w) (h : Ample L c C) (u : Profile L t A G f)
    {I : Finset ι} (v) (hv : v ∈ grid A I) :
    prodAt I v ∈ HB.domain L (∑ i ∈ I, w i) := by
  refine domain_mem h (u.pos.prod_grid hv _) ?_
  linarith [(l.block I v (mem_grid.mp hv).1).2,pos L (∑ i ∈ I, w i)]

theorem Lengths.routed (l : Lengths L A w) (h : Ample L c C) (u : Profile L t A G f)
    (be : Regime L y z (exp (t*L))) (hx : x ∈ full A)
    (hw : ∑ i, w i = 1+d) {r : ℝ} (hdr : d ≤ r) (hr : r ≤ 0.20561)
    (rt : Route univ w d r) :
    |total A G f (cutoff L β) (top L t y) y z| ≤ boxPrice L := by
  have ht : t ≤ β := exponent_le h.lp be.dhigh
  have ht₀ : 4/5 ≤ t := exponent_le h.lp be.dlow
  rcases rt with ⟨S,_,hl,hu⟩ | ⟨i,hi,_,hw',_,hr'⟩
  · have hg : SplitScale (∑ i ∈ Sᶜ, w i) (∑ i ∈ S, w i) := by
      obtain ⟨h₁,h₂⟩ := split_costs hdr hl hu
      have he := sum_add_sum_compl S w
      exact ⟨sum_nonneg fun i _ => l.nn i,sum_nonneg fun i _ => l.nn i,
        by linarith,by linarith⟩
    refine split_total (I:=Sᶜ) h be.ends hg u.dim u.pos u.small (l.domain h u) ?_ G _ _
    rw [compl_compl]; exact l.domain h u
  · have hin : 0.3 ≤ w i := by unfold upper α at hw';linarith
    have he : univ.erase i = others i := by ext; simp [others]
    let s := ∑ j ∈ others i, w j
    have hs : Grouping.rest univ w i = s := by rw [Grouping.rest,he]
    rw [hs] at hr'
    have hw₁ : 1+d-s = w i := by
      have hh := sum_erase_add (s:=univ) w hi
      rw [he] at hh
      unfold s
      linarith
    have g : Branch d s := by
      refine ⟨by linarith,sum_nonneg (fun j _ => l.nn j),hw₁.trans_ge hin,?_⟩
      rcases hr' with hl | hl
      · left;unfold lower α at hl;linarith
      · right;exact hl.after (by norm_num) (by norm_num)
    obtain ⟨hig,hcon,hop⟩ := l.short h u ht hx hin
    refine free_total h be.ends g h.low_cut (h.high_cut be ht₀) u.dim u.pos u.small
      (l.tag h u ht) hig ?_ hop hcon ?_
    · intro v hv
      obtain ⟨hl,hu⟩ := l.block (others i) v (mem_grid.mp hv).1
      exact (in_row (g.base h)).mpr ⟨hl,by dsimp [s];linarith [pos L (∑ j ∈ others i, w j)]⟩
    · intro m hm
      have hl := g.m_low h
      rw [hw₁] at hl ⊢
      exact ⟨(l.point i m hm).1,by linarith [(l.point i m hm).2]⟩

end PrimeGaps.HB
