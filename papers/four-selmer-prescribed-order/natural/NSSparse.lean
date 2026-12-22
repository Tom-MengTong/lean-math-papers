import NSTail

/-! A common measurable test for the two experiments on the same
set of group types. The sampling spaces need not be related. -/
open Real Filter Topology Finset FourSelmer.Flip FourSelmer.Sample FourSelmer.Gaussian
noncomputable section
open scoped Classical
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

variable {P : Measure} {m h : ℕ} {e A z : ℝ} {I : Type} [Fintype I]
  {a : I → ℝ} {x : I → Row}

def sparse (m : ℕ) (a : I → ℝ) (x : I → Row) (U : Set ℕ) : ℝ :=
  (∑ i, if (x i).order = 4^(m+1) ∧ (x i).j ∈ U then a i else 0) / orderMass m a x

lemma sparse_bounds (p : 0 < orderMass m a x) (ha : ∀ i, 0 ≤ a i) (U : Set ℕ) :
    sparse m a x U ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun i _ => ?_) p.le, (div_le_iff₀ p).mpr ?_⟩
  · split
    · exact ha i
    exact le_rfl
  rw [one_mul,orderMass]
  refine sum_le_sum (fun i _ => ?_)
  by_cases f : (x i).order = 4^(m+1)
  · simp only [f, true_and,↓reduceIte];split
    · exact le_rfl
    exact ha i
  simp [f]

lemma sparse_hist (m : ℕ) (a : I → ℝ) (x : I → Row) (U : Finset ℕ) :
    sparse m a x U = ∑ j ∈ U, hist m a x j / orderMass m a x := by
  rw [sparse,←sum_div]
  congr 1
  unfold hist
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases f : (x i).order = 4^(m+1)
  · simp [f,eq_comm]
  simp [f]

lemma sparse_low (R : Result A h m a x z) (hm : 10 ≤ m) :
    1-16*tiny m - 2*cap A*scale h ≤ sparse m a x (low m) := by
  let U := range (m/2+1)
  have w : low m = (U:Set ℕ) := by
    ext j
    simp only [U,low,Set.mem_ofPred_eq,Finset.mem_coe,mem_range]
    omega
  rw [w, sparse_hist]
  have b := ((abs_sum_le_sum_abs
    (fun j => hist m a x j/orderMass m a x-mu j) U).trans
      (R.summable.sum_le_tsum _ (fun _ _ => abs_nonneg _))).trans R.conditional
  rw [sum_sub_distrib] at b
  have t : 1-16*tiny m ≤ ∑ j ∈ U, mu j := outside_limit hm
  linarith only [t,(abs_le.mp b).1]

lemma byJ_bounds (H : Close P e) (L : OrderLaw P m e) (U : Set ℕ) :
    byJ P m U ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (H.pos _) L.nonempty.le, (div_le_iff₀ L.nonempty).mpr ?_⟩
  rw [one_mul]
  exact H.mono (fun _ h => ⟨h.1, Set.mem_univ _⟩)

lemma order_distance (H : Close P e) (L : OrderLaw P m e)
    (R : Result A h m a x z) (ha : ∀ i, 0 ≤ a i) (hm : 10 ≤ m) :
    0 ≤ 1 - variation (byJ P m) (sparse m a x) ∧
    1 - variation (byJ P m) (sparse m a x) ≤
      48*tiny m + 16*risk m e + 2*cap A*scale h := by
  have g (U : Set ℕ) : |byJ P m U - sparse m a x U| ≤ 1 := by
    have b := byJ_bounds H L U
    have r := sparse_bounds R.positive ha U
    exact abs_le.mpr (by constructor <;> linarith only [b.1,b.2,r.1,r.2])
  exact ⟨sub_nonneg.mpr (variation_le g),by linarith only [
    (abs_le.mp (event_le g (low m))).1,sparse_low R hm,inside_natural L hm]⟩

#print axioms sparse_hist
#print axioms order_distance
end FourSelmer.Natural
