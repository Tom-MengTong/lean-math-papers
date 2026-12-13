import PrimeGaps07998.TagShape

/-! Source information on the tuple, kept separate from the logarithms of box endpoints. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Profile (L t : ℝ) (A : Sets ι) (G : Finset ι) (f : Weights ι) : Prop where
  dim : Fintype.card ι ≤ 16
  pos : Positive A
  small : Small L A f
  opened : ∀ i ∈ G, ∀ m ∈ A i, p L 0.21 < m → Connected (A i) ∧ OpenWeight (f i)
  first : ∃ i j : ι, i ≠ j ∧ Gᶜ = {i,j} ∧ ∀ x ∈ full A, Allowed L t (x i) (x j)

structure Lengths (L : ℝ) (A : Sets ι) (w : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  point : ∀ i, ∀ n ∈ A i, p L (w i) ≤ n ∧ (n:ℝ) ≤ 3/2*p L (w i)
  block : ∀ I : Finset ι, ∀ x : Tuple ι, (∀ i ∈ I, x i ∈ A i) →
    p L (∑ i ∈ I, w i) ≤ prodAt I x ∧ (prodAt I x:ℝ) ≤ 3/2*p L (∑ i ∈ I, w i)

variable {A : Sets ι} {G : Finset ι} {f : Weights ι} {w : ι → ℝ}
  {L t c C d y z : ℝ} {x : Tuple ι}

theorem Lengths.shape (l : Lengths L A w) (h : Ample L c C)
    (u : Profile L t A G f) (hx : x ∈ full A) :
    ∃ i j : ι, i ≠ j ∧ Gᶜ = {i,j} ∧ Shape t (w i) (w j) := by
  obtain ⟨i,j,hij,hg,hh⟩ := u.first
  exact ⟨i,j,hij,hg,(hh x hx).shape h (l.point i _ (mem_full.mp hx i)).1
    (l.point j _ (mem_full.mp hx j)).1⟩

theorem Lengths.cap (l : Lengths L A w) (h : Ample L c C)
    (u : Profile L t A G f) (ht : t ≤ β) (hx : x ∈ full A) :
    (∑ i ∈ Gᶜ, w i) ≤ 0.20551 ∧ 1-t+(∑ i ∈ Gᶜ, w i)+0.00000001 ≤ 0.20561 := by
  obtain ⟨i,j,hij,hg,hh⟩ := l.shape h u hx
  rw [hg,sum_pair hij]
  constructor <;> linarith [(hh.cap ht).1,(hh.cap ht).2]

theorem Lengths.tag (l : Lengths L A w) (h : Ample L c C)
    (u : Profile L t A G f) (ht : t ≤ β) (x) (hx : x ∈ full A) :
    (prodAt Gᶜ x:ℝ) ≤ p L 2 := by
  have hh := (l.cap h u ht hx).1
  have hp := pos L (∑ i ∈ Gᶜ, w i)
  refine (l.block Gᶜ x (fun i _ => mem_full.mp hx i)).2.trans ?_
  exact (by linarith : 3/2*p L (∑ i ∈ Gᶜ, w i) ≤ 2*p L (∑ i ∈ Gᶜ, w i)).trans
    (h.shift (by unfold δ ρ Grouping.α;linarith))

theorem Lengths.short (l : Lengths L A w) (h : Ample L c C) (u : Profile L t A G f)
    (ht : t ≤ β) (hx : x ∈ full A) {i : ι} (hi : 0.3 ≤ w i) :
    i ∈ G ∧ Connected (A i) ∧ OpenWeight (f i) := by
  have hh := (l.cap h u ht hx).1
  have hin : i ∈ G := by
    by_contra hi'
    have he := single_le_sum (f:=w) (fun j _ => l.nn j) (mem_compl.mpr hi' : i ∈ Gᶜ)
    linarith
  refine ⟨hin,u.opened i hin _ (mem_full.mp hx i) (lt_of_lt_of_le ?_
    (l.point i _ (mem_full.mp hx i)).1)⟩
  exact exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) h.lp)

end PrimeGaps.HB
