import LCOld
import LCAdmit
import MXSlice

/-! The support conditions in (L) give all the required splitting
conditions for the two divisor axes. No assumption about the Selmer
group is used in this calculation. -/
open Finset FourSelmer.Place FourSelmer.NormGrid FourSelmer.Replace FourSelmer.Chart
open FourSelmer.Family.Residue
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {h n p : ℕ} {Q P B : Finset ℕ} {l k : ℤ} {F X : ℝ} {m : List ℕ}
    {S : Finset ℕ × Finset ℕ}

structure Links (I J : Finset ℕ) (l k : ℤ) (p : ℕ) (m : List ℕ) : Prop where
  iw : I ⊆ m.toFinset
  iy : J ⊆ m.toFinset
  w : Linked I (l*p)
  wk : Linked I k
  y : Linked J (l*p+k)
  yk : Linked J k

theorem linked_row (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    (u : Supported B l k F X) [NeZero (8 * ∏ b ∈ B, b)]
    (hM : 8 * ∏ b ∈ B, b ≤ h)
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h)
    (z : Scope P Q l k h) (hl : l ≠ 0) (hm : m ∈ tuples n Q) (hp : p ∈ P)
    (H : admissibleSets p (affineValue l k p) m S) :
    Links (primes m S.1) (primes m S.2) l k p m := by
  obtain ⟨hw,hy,hz⟩ := (sets_iff (z.free _ hp) (t:=width l k p) rfl).mp H
  have nd := pairwise_distinct z.pool.basic hm
  have iw := supported_on (hw.trans (filter_subset _ _))
  have iy := supported_on (hy.trans (filter_subset _ _))
  have iw' := iw.trans (from_tuple hm)
  have iy' := iy.trans (from_tuple hm)
  refine ⟨iw,iy,?_,linked_old hb u hM e iw' u.hk (dvd_mul_left _ _),?_,
    linked_old hb u hM e iy' u.hk (dvd_mul_left _ _)⟩
  · exact (linked_old hb u hM e iw' hl (dvd_mul_right _ _)).mul
      (linked_moving z.pool iw' (z.left hp (positive_on hw)))
  · have ee : (affineValue l k p:ℤ) = l*p+k := Int.toNat_of_nonneg (z.positive _ hp).le
    rw [←ee]
    refine linked_moving z.pool iy' (z.right hp (t:=width l k p) rfl (positive_on hy) ?_)
    rw [primes,sum_image (inj_entry nd (hy.trans (filter_subset _ _)))]
    exact sum_bits hz

#print axioms linked_row
end FourSelmer.Pick
