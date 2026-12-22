import NPEvents

/-! First-two-coordinate marginal of the infinite product law. -/
open Real Filter Topology Finset FourSelmer.Flip FourSelmer.GivenRank
noncomputable section
open scoped Classical
namespace FourSelmer.Walk

def pair (w : Path) := (w 0,w 1)
def markov (S : Set Path) := event (firstMass mu) S
def branch (b : ℕ) (S : Set Path) := event (firstMass (parityLaw b)) S

theorem first (r : ℕ) (S : Set ℕ) :
    event (run r) {w | w 0 ∈ S} = kernel r S := by
  unfold event
  rw [sum_path ((sum_run r).indicator _)]
  have d (j : ℕ) : (∑' w, {x : Path | x 0 ∈ S}.indicator (run r) (cons j w)) =
      if j ∈ S then K r j else 0 := by
    by_cases h : j ∈ S
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq,head_cons,h,↓reduceIte,run_cons,
        tsum_mul_left,(total_run j).tsum_eq,mul_one]
    simp [h]
  simp_rw [d]
  exact tsum_eq_sum (s:=range (r+1)) (fun j h => by
    simp [K_zero (show r < j by simp only [mem_range] at h;omega)])

theorem marginal (U : Set (ℕ × ℕ)) : markov (pair ⁻¹' U) = Natural.plane U := by
  rw [markov,event,sum_path ((full_mass mu_nonneg mu_mass).summable.indicator _)]
  refine tsum_congr (fun r => ?_)
  rw [←first,event,←tsum_mul_left]
  refine tsum_congr (fun w => ?_)
  rw [Set.indicator_apply,Set.indicator_apply,first_cons]
  change (if (r,w 0) ∈ U then _ else _) = mu r*(if (r,w 0) ∈ U then _ else _)
  split <;> simp

theorem fair (j : ℕ) : parityLaw 0 j + parityLaw 1 j = 2*mu j := by
  unfold parityLaw
  split_ifs <;> first | omega | ring

lemma initial (j : ℕ) :
    Tendsto (fun n => (K (2*n) j+K (2*n+1) j)/2) atTop (𝓝 (mu j)) := by
  have t := ((law_limit 0 j).add (law_limit 1 j)).div_const 2
  rw [fair, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
  simpa only [K,zero_add,add_comm 1] using t

theorem balanced (S : Set Path) : (branch 0 S + branch 1 S)/2 = markov S := by
  have h (b : ℕ) := (full_mass (parity_nonneg b) (parity_mass b)).summable.indicator S
  unfold branch markov event
  rw [←(h 0).tsum_add (h 1),←tsum_div_const]
  refine tsum_congr (fun w => ?_)
  simp only [Set.indicator_apply,firstMass]
  split
  · rw [←add_mul,fair];ring
  norm_num

lemma branch_bounds (b : ℕ) (S : Set Path) : branch b S ∈ Set.Icc (0:ℝ) 1 :=
  ⟨event_nn (first_nn (parity_nonneg b)) S,
    event_le_one (first_nn (parity_nonneg b)) (full_mass (parity_nonneg b) (parity_mass b)) S⟩

def nullPath : Path := fun _ => 0

lemma origin (b : ℕ) : branch b {nullPath} = parityLaw b 0 := by
  rw [branch,event_point,firstMass]
  rw [show product nullPath=1 from rigid (by decide : (0:ℕ) ≤ 1),mul_one];rfl

theorem identify {β : ℝ}
    (h : β*branch 0 {nullPath} + (1-β)*branch 1 {nullPath} = mu 0) :
    β = 1/2 := by
  have u : 0 < mu 0 := by
    unfold mu
    have g : 0 < rho := by linarith [Gaussian.rho_est.1]
    simp [D]; positivity
  rw [origin,origin] at h
  simp [parityLaw] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (β-1/2)*mu 0=0 by linarith)).resolve_right u.ne')

#print axioms marginal
#print axioms initial
#print axioms balanced
#print axioms identify
end FourSelmer.Walk
