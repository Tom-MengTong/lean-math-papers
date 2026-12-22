import NPProduct

/-! Distinct members of any finite family of paths are separated by a
finite prefix. The finite-dimensional distributions then bound their
total mass without first constructing a path measure. -/
open Real Finset Filter Topology
noncomputable section
open scoped Classical
namespace FourSelmer.Walk

def Detect (n : ℕ) (S : Finset Path) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i, i<n → x i=y i) → x=y

lemma detection (S : Finset Path) : ∃ n, Detect n S := by
  suffices ∀ᶠ n : ℕ in atTop, Detect n S from this.exists
  unfold Detect
  refine (S.eventually_all).2 (fun x _ => (S.eventually_all).2 (fun y _ => ?_))
  by_cases e : x=y
  · exact Eventually.of_forall fun _ _ => e
  obtain ⟨i,f⟩ := Function.ne_iff.mp e
  exact (eventually_gt_atTop i).mono fun _ h z => (f (z i h)).elim

def layer (S : Finset Path) (j : ℕ) := S.filter (fun x => x 0=j)

lemma tails {n : ℕ} {S : Finset Path} (h : Detect (n+1) S) (j : ℕ) :
    Detect n ((layer S j).image tail) := by
  intro u hu v hv f
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨xs,x₀⟩ := mem_filter.mp hx
  obtain ⟨ys,y₀⟩ := mem_filter.mp hy
  apply congrArg tail (h x xs y ys ?_)
  intro i hi
  cases i with
  | zero => exact x₀.trans y₀.symm
  | succ k => exact f k (by omega)

lemma layer_sum (r j : ℕ) (S : Finset Path) :
    ∑ x ∈ layer S j, run r x = K r j * ∑ w ∈ (layer S j).image tail, run j w := by
  have u : Set.InjOn tail (layer S j) := by
    intro x a y b e
    have v := (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm
    rw [←cons_tail x,←cons_tail y,v,e]
  rw [sum_image u,mul_sum]
  refine sum_congr rfl (fun w hw => ?_)
  rw [split r w,(mem_filter.mp hw).2]

lemma finite_bound (n : ℕ) (r : ℕ) (S : Finset Path) (h : Detect n S) :
    ∑ w ∈ S, run r w ≤ 1 := by
  induction n generalizing r S with
  | zero =>
    have y : S.card ≤ 1 := card_le_one.mpr (fun x a z b => h x a z b (by simp))
    refine (sum_le_card_nsmul S (run r) 1 (fun x _ => (product_bounds (cons r x)).2)).trans ?_
    simpa using (show (S.card:ℝ) ≤ 1 by exact_mod_cast y)
  | succ n ih =>
    let T := S.image fun x => x 0
    have a : ∀ x ∈ S, x 0 ∈ T := fun x b => mem_image_of_mem _ b
    rw [←sum_fiberwise_of_maps_to (g:=fun x => x 0) a]
    refine le_trans (sum_le_sum fun j _ => ?_) (K_finite r T)
    rw [←show layer S j = S.filter (fun x => x 0=j) by rfl,layer_sum]
    exact mul_le_of_le_one_right (K_nonneg r j) (ih j _ (tails h j))

lemma sum_run (r : ℕ) : Summable (run r) := by
  refine summable_of_sum_le (c:=1) (fun w => run_nn r w) (fun S => ?_)
  obtain ⟨n,u⟩ := detection S
  exact finite_bound n r S u

lemma mass_le (r : ℕ) : (∑' w, run r w) ≤ 1 := by
  refine (sum_run r).tsum_le_of_sum_le (fun S => ?_)
  obtain ⟨n,u⟩ := detection S
  exact finite_bound n r S u

#print axioms sum_run
#print axioms mass_le
end FourSelmer.Walk
