import NormalizeSlice
open Finset Filter Topology
noncomputable section
namespace FourSelmer.Flip

/-- Deterministic passage to the conditional group law. η is a raw
mass error on this order, not an error after conditioning. -/
theorem prescribed_order {p w : ℕ → ℝ} {g δ η : ℝ} {m N : ℕ}
    (hn : 3 ≤ N) (hm : N ≤ 2*m)
    (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hg : g ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ δ) (hl : ∀ j, j < N → |w j - g| ≤ δ)
    (hT : Summable (fun j => |p j - slice m w j|))
    (hη : ∑' j, |p j - slice m w j| ≤ η)
    (h : η + sliceError m N δ < 2*g) :
    let s := ∑' j, p j
    let ε := η + sliceError m N δ
    Summable p ∧ |s-2*g| ≤ ε ∧ 0 < s ∧
    Summable (fun j => |p j/s - mu j|) ∧
    ∑' j, |p j/s - mu j| ≤ 2*ε/(2*g-ε) := by
  obtain ⟨hs,he⟩ := slice_l1 hn hm hw hg hd hl
  have ha := hT.hasSum.add hs.hasSum
  have hi (j : ℕ) := abs_sub_le (p j) (slice m w j) (2*g*mu j)
  have hu := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hi ha.summable
  exact normalize_slice p hu ((hu.tsum_le_tsum hi ha.summable).trans
    (ha.tsum_eq.le.trans (add_le_add hη he))) h

theorem elementary_mass : mu 0 = rho/2 ∧ parityLaw 0 0 = rho := by
  simp [mu,parityLaw,D]
  ring
#print axioms prescribed_order
#print axioms elementary_mass
end FourSelmer.Flip
