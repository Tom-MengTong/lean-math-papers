import LimitMoment
open Finset Filter Topology
noncomputable section
namespace FourSelmer.Flip
local notation "q" => ((2:ℝ)⁻¹)

theorem mean_slice {w : ℕ → ℝ} {g δ : ℝ} {m N : ℕ}
    (hn : 3 ≤ N) (hm : N ≤ 2*m)
    (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hg : g ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ δ) (hl : ∀ j, j < N → |w j - g| ≤ j*δ) :
    Summable (fun j => |slice m w j - 2*g*mu j|) ∧
    ∑' j, |slice m w j - 2*g*mu j| ≤ sliceError m N (2*δ) := by
  let A := 4/3*q^(2*m-N)
  have hv := (major_mass N A 0).add ((weighted_mu.sub mu_mass).mul_left (2*δ))
  have bound (j : ℕ) :
      |slice m w j - 2*g*mu j| ≤ ((if j < N then A else 0) + 2*0*mu j + tailBase N*q^j) +
        2*δ*((2:ℝ)^j*mu j - mu j) := by
    let v (i : ℕ) := if i=j then w i else g
    have h₁ (i : ℕ) : v i ∈ Set.Icc (0:ℝ) 1 := by unfold v; split; exact hw i; exact hg
    have h₂ (i : ℕ) (hi : i < N) : |v i-g| ≤ (j:ℝ)*δ := by
      unfold v
      split
      · rename_i e; subst i; exact hl _ hi
      · simp; positivity
    have h₃ := slice_point hn hm h₁ hg (by positivity : 0 ≤ (j:ℝ)*δ) h₂ j
    rw [show slice m v j = slice m w j by simp [v,slice]] at h₃
    have hj : (j:ℝ) + 1 ≤ (2:ℝ)^j := by exact_mod_cast Nat.lt_two_pow_self
    apply h₃.trans
    unfold A
    linarith [mul_le_mul_of_nonneg_right hj (mul_nonneg hd (mu_nonneg j))]
  have hu := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) bound hv.summable
  refine ⟨hu,(hu.tsum_le_tsum bound hv.summable).trans_eq (hv.tsum_eq.trans ?_)⟩
  unfold sliceError A
  ring
#print axioms mean_slice
end FourSelmer.Flip
