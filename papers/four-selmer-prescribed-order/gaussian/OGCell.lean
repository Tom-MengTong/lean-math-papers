import OGParity
import OGWindow
import NGClip

/-! At a central binomial outcome the lower truncation is inactive.
The parity used outside the window is the untruncated one. -/
open Real Finset Filter FourSelmer.Flip FourSelmer.Gaussian FourSelmer.Signs
noncomputable section
namespace FourSelmer.Central

def inside (h r : ℕ) : Prop := |(r:ℝ)-2*h| ≤ 4 * span h
instance (h r : ℕ) : Decidable (inside h r) := by unfold inside;infer_instance
def cell (h r : ℕ) := if inside h r then (law r 0:ℝ) else 0

lemma cell_bounds (h r : ℕ) : cell h r ∈ Set.Icc (0:ℝ) 1 := by
  unfold cell
  split
  · exact zeroLaw _
  · exact ⟨le_rfl,zero_le_one⟩

lemma rough (h t k : ℕ) : |cell h (shifted t k)-evenPart t k| ≤ 4 := by
  have a := cell_bounds h (shifted t k)
  have b := rho_est
  unfold evenPart
  split <;> exact abs_le.mpr ⟨by linarith [a.1,a.2],by linarith [a.1,a.2]⟩

variable {h t k : ℕ}

lemma central_shift (hh : 16 ≤ h) (ht : 1 ≤ t) (hp : (t:ℝ) ≤ span h)
    (hk : |(k:ℝ)-2*h| < span h) :
    h ≤ shifted t k ∧ inside h (shifted t k) ∧
    ((shifted t k)%2=0 ↔ (k+1)%2=t%2) := by
  obtain ⟨l,r⟩ := abs_lt.mp hk
  have a := twice_le hh
  have b : (1:ℝ) ≤ t := by exact_mod_cast ht
  have c : h+t ≤ k+1 := by
    exact_mod_cast (show (h:ℝ)+t ≤ k+1 by linarith)
  unfold inside shifted
  refine ⟨by omega,?_,by omega⟩
  rw [Nat.cast_sub (by omega : t ≤ k+1),Nat.cast_add,Nat.cast_one]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma fine (hh : 16 ≤ h) (ht : 1 ≤ t) (hp : (t:ℝ) ≤ span h)
    (hk : |(k:ℝ)-2*h| < span h) :
    |cell h (shifted t k)-evenPart t k| ≤ 4/3*((2:ℝ)⁻¹)^h := by
  obtain ⟨a,b,c⟩ := central_shift hh ht hp hk
  simp only [cell,ite_eq_left b,evenPart,←c]
  exact (zero_compare _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) a) (by norm_num))

#print axioms fine
end FourSelmer.Central
