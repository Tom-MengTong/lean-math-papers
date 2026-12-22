import NPTransition
open Real Finset Filter Topology FourSelmer.Flip
noncomputable section
namespace FourSelmer.Walk

def segment (w : Path) (n : ℕ) := ∏ i ∈ range n, K (w i) (w (i+1))
def product (w : Path) := ⨅ n, segment w n
def run (r : ℕ) (w : Path) := product (cons r w)

lemma segment_nn (w : Path) (n : ℕ) : 0 ≤ segment w n :=
  prod_nonneg fun _ _ => K_nonneg _ _

lemma decreasing (w : Path) : Antitone (segment w) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  rw [segment,prod_range_succ]
  exact mul_le_of_le_one_right (segment_nn w n) (K_le _ _)

lemma converges (w : Path) : Tendsto (segment w) atTop (𝓝 (product w)) :=
  tendsto_atTop_ciInf (decreasing w) ⟨0,by rintro _ ⟨n,rfl⟩;exact segment_nn w n⟩

lemma product_bounds (w : Path) : product w ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨ge_of_tendsto (converges w) (Eventually.of_forall (segment_nn w)),?_⟩
  refine le_of_tendsto (converges w) (Eventually.of_forall fun n => ?_)
  exact ((decreasing w) (Nat.zero_le n)).trans_eq (by simp [segment])

lemma expand (w : Path) : product w = K (w 0) (w 1) * product (tail w) := by
  have a := (converges w).comp (tendsto_add_atTop_nat 1)
  have b := (converges (tail w)).const_mul (K (w 0) (w 1))
  exact tendsto_nhds_unique a (b.congr (fun n => by
    change _ = segment w (n+1)
    unfold segment
    rw [prod_range_succ',mul_comm]
    rfl))

lemma split (r : ℕ) (w : Path) : run r w = K r (w 0)*run (w 0) (tail w) := by
  rw [run,run,cons_tail]
  exact expand (cons r w)

lemma run_cons (r j : ℕ) (w : Path) : run r (cons j w) = K r j*run j w :=
  split r (cons j w)

lemma run_nn (r : ℕ) (w : Path) : 0 ≤ run r w := (product_bounds _).1

lemma rigid {r : ℕ} (h : r ≤ 1) : product (fun _ => r) = 1 := by
  have t : K r r = 1 := by
    rw [K_diag,Nat.choose_eq_zero_of_lt (by omega),pow_zero]
  unfold product
  simp [segment,t]

lemma support (w : Path) (h : product w ≠ 0) : Antitone w := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  by_contra! f
  have z := K_zero f
  have a : segment w (n+1) = 0 := by rw [segment,prod_range_succ,z,mul_zero]
  have t := le_of_tendsto (converges w) (eventually_atTop.2
    ⟨n+1,fun _ e => ((decreasing w) e).trans_eq a⟩)
  exact h (le_antisymm t (product_bounds w).1)

#print axioms converges
#print axioms split
#print axioms support
end FourSelmer.Walk
