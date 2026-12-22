import PaperPool

/-! The reciprocal sum of exceptional divisors, with all intervals combined.
Only the weighted BV hypothesis and an explicit lower bound on the prime count
are left outside this theorem. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

theorem exp_saving {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    exp (-2*x) * x^n ≤ (n.factorial:ℝ) := by
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  have h := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp x hx n)
  exact h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity))

private theorem endpoint_cost {h : ℕ} {x c : ℝ} (hh : 1 ≤ h) (hc : 0 < c)
    (hx : cutoff h/2 ≤ x) (hx' : x ≤ cutoff h) (r : ℕ) :
    c*x / x.log^((r+1:ℕ):ℝ) * (h:ℝ)^(r+1) ≤ c*cutoff h := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos _) ((lower_endpoint hh).1.trans hx)
  have hh0 : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hl : (h:ℝ) ≤ log x := by
    rw [← exp_le_exp,exp_log hx0]
    exact (exp_le_exp.mpr (by linarith : (h:ℝ) ≤ 79*h)).trans ((lower_endpoint hh).1.trans hx)
  have hl' := hh0.trans_le hl
  have hZ : 0 < cutoff h := exp_pos _
  rw [Real.rpow_natCast,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  gcongr

private theorem short_budget {h N M : ℕ} {K c S : ℝ}
    (hh : 1 ≤ h) (hn : 0 < (N : ℝ)) (hc : 0 < c)
    (hd : cutoff h ≤ K*h*N) (r : ℕ)
    (hs : S*N ≤ 3*M * (c*cutoff h / (cutoff h).log^((r+1:ℕ):ℝ) +
        c*(cutoff h/2) / (cutoff h/2).log^((r+1:ℕ):ℝ))) :
    S*(h:ℝ)^r ≤ 6*M*c*K := by
  have hhalf : cutoff h/2 ≤ cutoff h := half_le_self (exp_pos _).le
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  apply le_of_mul_le_mul_right _ (mul_pos hh' hn)
  calc
    _ = S*N * (h:ℝ)^(r+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (h:ℝ)^(r+1))
    _ ≤ 3*M*(c*cutoff h + c*cutoff h) := by
      rw [mul_assoc,add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (endpoint_cost hh hc hhalf le_rfl r)
        (endpoint_cost hh hc le_rfl hhalf r)) (by positivity)
    _ = 6*M*c * cutoff h := by ring
    _ ≤ 6*M*c * (K*h*N) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

/-- A power bound in h. The cap 2^(D h²) includes the manuscript range
g ≤ sqrt(N_p) once the fixed constant D is chosen large enough. -/
def Exception (M D h : ℕ) (Q : Finset ℕ) (g : ℕ) : Prop :=
  1 < g ∧ g ≤ 2^(D*h^2) ∧ Squarefree g ∧ Odd g ∧ M.Coprime g ∧
  4 * (negative Q g).card < Q.card

theorem exceptions_negligible (weighted : WeightedBV) {M : ℕ} [NeZero M]
    {A : Finset (ZMod M)} (ha : Allowed A) {K : ℝ} (hk : 0 < K) (D r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      cutoff h ≤ K*h*(window A h).card →
      ∀ G : Finset ℕ, (∀ g ∈ G, Exception M D h (window A h) g) →
        (∑ g ∈ G, (g : ℝ)⁻¹) * (h:ℝ)^r ≤ C := by
  obtain ⟨c,hc,H⟩ := small_reciprocal weighted ((r+1:ℕ):ℝ)
    (by exact_mod_cast Nat.succ_pos r)
  obtain ⟨u,hu,U⟩ := interval_cost
  have hm0 : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  refine ⟨6*M*c*K+u*D*(r+2).factorial,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop M,eventually_ge_atTop D,
    eventually_ge_atTop ⌈K⌉₊] with h hh hm hd hk'
  intro hden G hG
  have hh' := density_floor ((Nat.le_ceil K).trans (Nat.cast_le.mpr hk')) hden
  have hn := (exp_pos _).trans_le hh'
  have hq := ha.pool h
  have hh0 : 0 < firstCut h := Nat.floor_pos.mpr
    (one_le_exp_iff.mpr (by positivity))
  have he g (hg : g ∈ G) : Exceptional (window A h) g := by
    obtain ⟨h₁,h₂,_,_,_,h₃⟩ := hG g hg
    exact ⟨h₃, (Nat.mul_le_mul_left 6 (zero_count hq (by omega) h₂)).trans
      (zero_budget hd hh hh')⟩
  let B := G.filter fun g => g ≤ firstCut h
  let F := G.filter fun g => ¬g ≤ firstCut h
  have hB : (∑ g ∈ B, (g : ℝ)⁻¹) * (h:ℝ)^r ≤ 6*M*c*K := by
    refine short_budget hh hn hc hden r (H (lower_endpoint hh).2 (half_le_self (exp_pos _).le)
      ha.units hq ?_)
    intro g hg
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hg
    obtain ⟨a,_,b,c,d,_⟩ := hG g h₁
    exact ⟨a,b,c,d,he g h₁,small_index hh hm h₂⟩
  have hF : (∑ g ∈ F, (g : ℝ)⁻¹) ≤ (↑(D*h^2:ℕ):ℝ) * (u*exp (-2*h)) := by
    refine dyadic_cover F ?_ (D*h^2) F (Subset.refl F) (T:=firstCut h) ?_
    · intro t ht B' hs hmem
      refine U hh ht hq hh' ?_
      intro g hg
      have h := (mem_filter.mp (hs hg)).1
      obtain ⟨_,_,a,b,_,_⟩ := hG g h
      exact ⟨(hmem _ hg).1,(hmem _ hg).2,b,a,he g h⟩
    · intro g hg
      obtain ⟨a,b⟩ := mem_filter.mp hg
      exact ⟨lt_of_not_ge b, (hG g a).2.1.trans (Nat.le_mul_of_pos_right _ hh0)⟩
  have hF' : (∑ g ∈ F, (g : ℝ)⁻¹) * (h:ℝ)^r ≤ u*D*(r+2).factorial := by
    refine (mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ (h:ℝ)^r)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (exp_saving (Nat.cast_nonneg (α:=ℝ) h) (r+2)) (by positivity : 0 ≤ u*D))
    push_cast
    exact le_of_eq (by rw [pow_add]; ring)
  rw [← sum_filter_add_sum_filter_not G (fun g => g ≤ firstCut h),add_mul]
  exact add_le_add hB hF'

#print axioms exceptions_negligible
end
end FourSelmer
