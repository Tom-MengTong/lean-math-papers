import NCCase

/-! Smith I Definition 1.4 and the parity-invariant branch of Smith II
Case 2.13 use limits of uniform alternating matrix probabilities.
These agree with the closed distributions used throughout the paper. -/
open Filter Topology FourSelmer.Flip FourSelmer.Walk
noncomputable section
namespace FourSelmer.Smith

def initial (b j : ℕ) := limUnder atTop (fun n : ℕ => K (2*n+b) j)
def averaged (j : ℕ) := limUnder atTop (fun n : ℕ => (K (2*n) j + K (2*n+1) j)/2)

lemma along (b j : ℕ) :
    Tendsto (fun n : ℕ => K (2*n+b) j) atTop (𝓝 (parityLaw b j)) := by
  simpa only [K,Nat.add_comm b] using law_limit b j

lemma avg (j : ℕ) :
    Tendsto (fun n : ℕ => (K (2*n) j+K (2*n+1) j)/2) atTop (𝓝 (mu j)) := by
  have e : (parityLaw 0 j+parityLaw 1 j)/2 = mu j := by
    rcases show j%2=0 ∨ j%2=1 by omega with q|q <;> norm_num [parityLaw,q]
  exact e ▸ ((along 0 j).add (along 1 j)).div_const 2

theorem branch_eq : initial = parityLaw :=
  funext fun b => funext fun j => (along b j).limUnder_eq

theorem averaged_eq : averaged = mu := funext fun j => (avg j).limUnder_eq

def weight (P : ℕ → ℝ) (w : Path) := P (w 0) * limUnder atTop (segment w)

lemma weight_eq (P : ℕ → ℝ) : weight P = firstMass P := by
  funext w
  exact congrArg (P (w 0) * ·) (converges w).limUnder_eq

theorem zero_weight : weight averaged nullPath = mu 0 := by
  rw [averaged_eq,weight_eq,firstMass,show product nullPath=1 from
    Walk.rigid (by decide : (0:ℕ) ≤ 1),mul_one]
  rfl

#print axioms branch_eq
#print axioms zero_weight
end FourSelmer.Smith
