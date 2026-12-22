import NPSub

/-! No lost mass at infinity. For r > 1 the self-loop probability
is strictly less than one. At the two absorbing states there is a
single path with mass one. -/
open Real Filter Finset Topology
noncomputable section
open scoped Classical
namespace FourSelmer.Walk

lemma sum_path {f : Path → ℝ} (h : Summable f) :
    ∑' w, f w = ∑' j, ∑' v, f (cons j v) :=
  (headTail.tsum_eq f).symm.trans ((headTail.summable_iff.mpr h).tsum_prod)

def total (r : ℕ) := ∑' w, run r w

lemma recurrence (r : ℕ) : total r = ∑ j ∈ range (r+1), K r j * total j := by
  rw [total,sum_path (sum_run r)]
  simp_rw [run_cons,tsum_mul_left]
  exact tsum_eq_sum (fun j hj => by simp [K_zero (show r<j by simp only [mem_range] at hj;omega)])

theorem normalized (r : ℕ) : total r = 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases b : r ≤ 1
    · refine le_antisymm (mass_le r) ?_
      have z : run r (fun _ => r) = 1 := by
        change product (cons r (fun _ => r)) = 1
        rw [show cons r (fun _ => r) = (fun _ => r) by funext i;cases i <;> rfl]
        exact rigid b
      exact z.ge.trans ((sum_run r).le_tsum _ (fun w _ => run_nn r w))
    have v := recurrence r
    rw [sum_range_succ] at v
    have g : (∑ j ∈ range r, K r j * total j) = ∑ j ∈ range r, K r j :=
      sum_congr rfl (fun j hj => by rw [ih j (mem_range.mp hj),mul_one])
    rw [g] at v
    have u : (∑ j ∈ range (r+1), K r j) = 1 := by
      unfold K
      exact_mod_cast Flip.mass r (r+1) (Nat.lt_succ_self _)
    rw [sum_range_succ] at u
    have p := mul_eq_zero.mp (show (1-K r r)*(total r-1)=0 by linarith only [v,u])
    exact sub_eq_zero.mp (p.resolve_left (sub_ne_zero.mpr (K_strict (by omega : 2≤r)).ne'))

theorem total_run (r : ℕ) : HasSum (run r) 1 :=
  (sum_run r).hasSum_iff.2 (normalized r)

def firstMass (p : ℕ → ℝ) (w : Path) := p (w 0)*product w

lemma first_cons (p : ℕ → ℝ) (r : ℕ) (w : Path) :
    firstMass p (cons r w) = p r * run r w := rfl

lemma first_nn {p : ℕ → ℝ} (h : ∀ r, 0 ≤ p r) (w : Path) :
    0 ≤ firstMass p w := mul_nonneg (h _) (product_bounds w).1

theorem full_mass {p : ℕ → ℝ} (h : ∀ r, 0 ≤ p r) (u : HasSum p 1) :
    HasSum (firstMass p) 1 := by
  have m (r : ℕ) : HasSum (fun w => firstMass p (cons r w)) (p r) := by
    simpa only [first_cons, mul_one] using (total_run r).mul_left (p r)
  have e : Summable (firstMass p) := by
    apply headTail.summable_iff.mp
    refine (summable_prod_of_nonneg (fun x => first_nn h (headTail x))).2
      ⟨fun r => (m r).summable,?_⟩
    exact u.summable.congr (fun r => (m r).tsum_eq.symm)
  rw [e.hasSum_iff,sum_path e]
  exact (tsum_congr (fun r => (m r).tsum_eq)).trans u.tsum_eq

#print axioms normalized
#print axioms full_mass
end FourSelmer.Walk
