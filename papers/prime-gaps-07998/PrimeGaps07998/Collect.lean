import PrimeGaps07998.Multiplicities

/-! Exact compression of any tagged sum, with independent control of each fiber. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {α β : Type} [DecidableEq β] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Finset α} {T : Finset β} {j : α → β} {f : α → ℝ}
  {L c C : ℝ} {I : Finset ι} {A : Sets ι} {n : ℕ}

def collect (S : Finset α) (j : α → β) (f : α → ℝ) (t : β) :=
  ∑ x ∈ S with j x = t, f x

theorem reindex (hj : ∀ x ∈ S, j x ∈ T) (f : α → ℝ) (g : β → ℝ) :
    (∑ x ∈ S, f x*g (j x)) = ∑ t ∈ T, collect S j f t * g t := by
  rw [← sum_fiberwise_of_maps_to hj]
  refine sum_congr rfl fun t _ => ?_
  rw [collect,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem collect_le {D E : ℝ} {t : β}
    (hf : ∀ x ∈ S, |f x| ≤ D) (hd : 0 ≤ D) (he : ((S.filter (fun x => j x = t)).card:ℝ) ≤ E) :
    |collect S j f t| ≤ E*D := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x hx =>
    hf x (mem_filter.mp hx).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he hd

theorem Ample.collect_grid (h : Ample L c C) (hd : Fintype.card ι ≤ 16)
    (ha : Positive A) {v : Tuple ι → ℝ} (hv : ∀ x ∈ grid A I, |v x| ≤ B L^16)
    (hn : (n:ℝ) ≤ p L 4) :
    |collect (grid A I) (prodAt I) v n| ≤ B L^32 := by
  exact (collect_le hv (by positivity) (h.fiber hd ha I hn)).trans_eq (by ring)

theorem full_grid (A : Sets ι) : full A = grid A univ := by simp [full,grid]

theorem prod_split (I : Finset ι) (x : Tuple ι) :
    prodAt univ x = prodAt I x * prodAt Iᶜ x := (prod_mul_prod_compl I x).symm

theorem Positive.prod (ha : Positive A) {x : Tuple ι} (hx : x ∈ full A) (G : Finset ι) :
    0 < prodAt G x := prod_pos fun i _ => ha i _ (mem_full.mp hx i)

theorem Ample.collect_pair (h : Ample L c C) (hd : Fintype.card ι ≤ 16)
    (ha : Positive A) (G : Finset ι) {R : Finset (Tuple ι)} (hr : R ⊆ full A)
    {v : Tuple ι → ℝ} (hv : ∀ x ∈ R, |v x| ≤ B L^16)
    {k q : ℕ} (hn : (↑(k*q):ℝ) ≤ p L 4) :
    |collect R (fun x => (prodAt G x,prodAt Gᶜ x)) v (k,q)| ≤ B L^32 := by
  refine (collect_le hv (by positivity) (h.multiplicity hd hn ?_)).trans_eq (by ring)
  intro x hx
  obtain ⟨hu,he⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have ht := ha.prod (hr hu) univ
  rw [prod_split G,h₁,h₂] at ht ⊢
  exact ⟨rfl,ht⟩

end PrimeGaps.HB
