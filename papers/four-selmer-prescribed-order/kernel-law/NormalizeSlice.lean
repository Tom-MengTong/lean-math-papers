import WeightedSlice
open Finset Filter Topology
noncomputable section
namespace FourSelmer.Flip

/-- Separate total-mass and normalized errors on any prescribed order.
The raw input need not have mass one. -/
theorem normalize_slice (p : ℕ → ℝ) {c ε : ℝ}
    (hs : Summable (fun j => |p j - c*mu j|))
    (he : ∑' j, |p j - c*mu j| ≤ ε) (h : ε < c) :
    let s := ∑' j, p j
    Summable p ∧ |s-c| ≤ ε ∧ 0 < s ∧
    Summable (fun j => |p j/s - mu j|) ∧
    ∑' j, |p j/s - mu j| ≤ 2*ε/(c-ε) := by
  let s := ∑' j, p j
  have ha : Summable (fun j => p j - c*mu j) := summable_abs_iff.mp hs
  have hc : HasSum (fun j => c*mu j) c := by simpa using mu_mass.mul_left c
  have hp : Summable p := by simpa using ha.add hc.summable
  have hb : |s-c| ≤ ε := by
    have hv : ∑' j, (p j - c*mu j) = s-c := (hp.hasSum.sub hc).tsum_eq
    rw [← hv]
    apply le_trans _ he
    apply abs_le.mpr
    constructor
    · rw [← tsum_neg]
      exact hs.neg.tsum_le_tsum (fun j => neg_abs_le _) ha
    · exact ha.tsum_le_tsum (fun j => le_abs_self _) hs
  have hε := (abs_nonneg _).trans hb
  have hl : c-ε ≤ s := by linarith [(abs_le.mp hb).1]
  have ht : 0 < s := by linarith
  have hm := (hs.hasSum.add (mu_mass.mul_left |s-c|)).div_const s
  have hi (j : ℕ) : |p j/s - mu j| ≤ (|p j-c*mu j| + |s-c| * mu j)/s := by
    rw [show p j/s - mu j = ((p j-c*mu j) - (s-c)*mu j)/s by field_simp; ring,
      abs_div,abs_of_pos ht]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [sub_eq_add_neg (p j-c*mu j)]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_mul,abs_of_nonneg (mu_nonneg j)])
  have hu := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hi hm.summable
  refine ⟨hp,hb,ht,hu,(hu.tsum_le_tsum hi hm.summable).trans ?_⟩
  rw [hm.tsum_eq]
  exact (div_le_div_of_nonneg_right (show _ ≤ 2*ε by linarith) ht.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) hl)
#print axioms normalize_slice
end FourSelmer.Flip
