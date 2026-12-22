import NPNormalize
open Real Finset Filter Topology
noncomputable section
open scoped Classical
namespace FourSelmer.Walk

variable {α β : Type} {p q : α → ℝ}

def event (p : α → ℝ) (S : Set α) := ∑' x, S.indicator p x

lemma event_point (p : α → ℝ) (x : α) : event p {x} = p x := by
  simp [event, Set.indicator_apply]

lemma event_all (p : α → ℝ) : event p Set.univ = ∑' i, p i := by
  simp [event]

lemma event_nn (hn : ∀ a, 0 ≤ p a) (S : Set α) : 0 ≤ event p S :=
  tsum_nonneg (Set.indicator_nonneg (fun a _ => hn a))

lemma event_mono (hn : ∀ a, 0 ≤ p a) (h : Summable p) :
    Monotone (event p) := by
  intro S T st
  apply (h.indicator S).tsum_le_tsum _ (h.indicator T)
  intro x
  by_cases z : x ∈ S
  · simp [z,st z]
  rw [Set.indicator_of_notMem z]
  exact Set.indicator_nonneg (fun a _ => hn a) x

lemma event_le_one (hn : ∀ a, 0 ≤ p a) (h : HasSum p 1) (S : Set α) :
    event p S ≤ 1 :=
  (event_mono hn h.summable (Set.subset_univ S)).trans_eq ((event_all p).trans h.tsum_eq)

lemma event_diff (hp : Summable p) (hq : Summable q) (S : Set α) :
    |event p S - event q S| ≤ ∑' i, |p i - q i| := by
  have s := hp.indicator S
  have t := hq.indicator S
  have d := norm_tsum_le_tsum_norm (s.sub t).norm
  rw [s.tsum_sub t,Real.norm_eq_abs] at d
  refine d.trans ((s.sub t).norm.tsum_le_tsum ?_ (hp.sub hq).abs)
  intro x
  simp only [Real.norm_eq_abs,Set.indicator_apply]
  split
  · exact le_rfl
  simp

def count (s : Finset α) (f : α → β) (S : Set β) : ℝ :=
  ∑ i ∈ s, if f i ∈ S then 1 else 0

def empirical (s : Finset α) (f : α → β) (w : β) : ℝ :=
  (∑ i ∈ s, if w = f i then (1:ℝ) else 0) / s.card

lemma empirical_sum (s : Finset α) (f : α → β) :
    HasSum (empirical s f) ((s.card:ℝ)/s.card) := by
  unfold empirical
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (hasSum_sum (s:=s) (f:=fun i w => if w=f i then (1:ℝ) else 0)
      (fun i _ => hasSum_ite_eq (f i) (1:ℝ))).div_const (s.card:ℝ)

lemma count_event (s : Finset α) (f : α → β) (S : Set β) :
    event (empirical s f) S = count s f S / s.card := by
  unfold event count
  refine HasSum.tsum_eq ?_
  have h := (hasSum_sum (s:=s) (f:=fun i w =>
    if w=f i then (if f i ∈ S then (1:ℝ) else 0) else 0)
    (fun i _ => hasSum_ite_eq (f i) (if f i ∈ S then (1:ℝ) else 0))).div_const (s.card:ℝ)
  refine h.congr_fun (fun w => ?_)
  rw [Set.indicator_apply,empirical]
  by_cases b : w ∈ S
  · rw [ite_eq_left b]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    by_cases e : w=f i
    · simp [←e,b]
    simp [e]
  rw [ite_eq_right b]
  symm
  rw [sum_eq_zero (fun i _ => ?_),zero_div]
  by_cases e : w=f i
  · simp [←e,b]
  simp [e]

#print axioms event_diff
#print axioms count_event
end FourSelmer.Walk
