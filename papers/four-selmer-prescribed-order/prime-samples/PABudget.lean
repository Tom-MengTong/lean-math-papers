import PASieve

/-! Total finite budget with a single sum of discrepancies over an
initial segment. The two uses of this sum avoid needing disjointness
between the base modulus and its refinements. -/
open Finset Real
namespace FourSelmer.PrimeSample
noncomputable section

def moduli (x : ℝ) := Icc 1 ⌊(x/2)^(1/4:ℝ)⌋₊
def errorSum (x : ℝ) := ∑ q ∈ moduli x, dev x q

theorem Slice.budget {M : ℕ} [NeZero M] {a : ZMod M} {x A : ℝ} {l k : ℤ} {R : ℕ}
    (S : Slice a x A l k) (hx : 0 ≤ x) (hp : 0 ≤ A*x) (he : 0 < R)
    (hR : (R:ℝ) ≤ x/2) (ht : M*(R*R) ≤ ⌊(x/2)^(1/4:ℝ)⌋₊) :
    ((cell a x).card:ℝ)/2 ≤ (sifted a x l k).card + 2 * errorSum x + A*x/R := by
  have hm : 0 < M := NeZero.pos _
  have hbase : M ∈ moduli x :=
    mem_Icc.mpr ⟨hm,(Nat.le_mul_of_pos_right M (Nat.mul_pos he he)).trans ht⟩
  have hmods : mods M R ⊆ moduli x := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨i,j⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    have u : 0 < q := by omega
    exact mem_Icc.mpr ⟨Nat.mul_pos hm (Nat.mul_pos u u),
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul j j)).trans ht⟩
  have NN (q : ℕ) (h : q ∈ moduli x) := dev_nonneg x (mem_Icc.mp h).1
  have e : dev x M ≤ errorSum x := single_le_sum NN hbase
  have f : (∑ t ∈ mods M R, dev x t) ≤ errorSum x :=
    sum_le_sum_of_subset_of_nonneg hmods fun q h _ => NN q h
  linarith [S.totals R,S.big_tail he hp, S.small_tail hx hR,dev_nonneg x hm]

#print axioms Slice.budget
end
end FourSelmer.PrimeSample
