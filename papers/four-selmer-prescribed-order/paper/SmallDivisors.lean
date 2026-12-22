import FixedClasses
import PoolBounds
import Weighted

/-! Cancellation of the main term and compensation by the reciprocal weight. -/

open Finset Real BombieriVinogradov
namespace FourSelmer
noncomputable section

def discrepancy (x y : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |((Real.primeCountingZMod x q a : ℝ) - Real.primeCountingZMod y q a) -
    (pi x - pi y) / q.totient|

variable {M g : ℕ} {x y : ℝ} {A : Finset (ZMod M)}

/-- Finite, unconditional, and valid for any real endpoints. -/
theorem class_bound [NeZero M] [NeZero g] (hy : y ≤ x)
    (ha : ∀ a ∈ A, IsUnit a) (hc : M.Coprime g)
    (hg : 1 < g) (hs : Squarefree g) (ho : Odd g) :
    |score (primePool A x y) g| ≤ (M*g : ℕ) * discrepancy x y (M*g) := by
  let q := M*g
  let c := (pi x - pi y) / q.totient
  let w := weight A hc
  let d : ZMod q → ℝ := fun a =>
    (Real.primeCountingZMod x q a : ℝ) - Real.primeCountingZMod y q a
  have hsum : ∑ a, w a = 0 := weight_zero A hc hg hs ho
  have hmain : (∑ a, w a * (d a - c)) = score (primePool A x y) g := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,hsum,zero_mul,sub_zero]
    exact (fixed_class_identity A hc hy).symm
  have major (a : (ZMod q)ˣ) : |d a - c| ≤ discrepancy x y q :=
    le_ciSup (Set.finite_range (fun a : (ZMod q)ˣ => |d a - c|)).bddAbove a
  have hpoint (a : ZMod q) : |w a * (d a - c)| ≤ discrepancy x y q := by
    by_cases h : w a = 0
    · rw [h,zero_mul,abs_zero]
      exact (abs_nonneg _).trans (major 1)
    obtain ⟨u,hu⟩ := weight_support ha hc a h
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le A hc a)).trans ?_
    rw [← hu]
    exact major u
  rw [← hmain]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hpoint a).trans ?_)
  simp [q,ZMod.card]

/-- The factor g from the progression count is canceled before summing over g.
Keeping the factor M is enough for a fixed union of classes. -/
theorem small_finite [NeZero M] (hy : y ≤ x) (ha : ∀ a ∈ A, IsUnit a)
    (G : Finset ℕ) (hG : ∀ g ∈ G, 1 < g ∧ Squarefree g ∧ Odd g ∧ M.Coprime g ∧
      Exceptional (primePool A x y) g)
    {Z : ℕ} (hq : Pool Z (primePool A x y)) :
    (∑ g ∈ G, (g : ℝ)⁻¹) * (primePool A x y).card ≤
      3 * M * ∑ q ∈ G.image (M * ·), discrepancy x y q := by
  have hinj : Set.InjOn (M * ·) (G : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos M) h
  rw [sum_image hinj,mul_sum,sum_mul]
  refine sum_le_sum fun g hg => ?_
  obtain ⟨hg1,hs,ho,hc,he⟩ := hG g hg
  have : NeZero g := ⟨by omega⟩
  have hm := (le_abs_self _).trans (class_bound hy ha hc hg1 hs ho)
  rw [inv_mul_le_iff₀ (by positivity : 0 < (g : ℝ))]
  calc
    _ ≤ _ := exceptional_score hq ho he
    _ ≤ 3 * ((M*g : ℕ) * discrepancy x y (M*g)) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = _ := by push_cast; ring

/-- The exact remaining upstream hypothesis, as in Weighted.lean. -/
def WeightedBV : Prop :=
  ∀ theta < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ),
      ∃ C > (0 : ℝ), ∀ {X : ℝ}, 3 ≤ X →
        WeightedBombieriVinogradov.averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) ≤
          C * (X / (Real.log X) ^ A)

/-- Conditional only on the weighted theorem. No separate prime-in-progressions
error bound, equidistribution hypothesis or character-cancellation input. -/
theorem small_reciprocal (weighted : WeightedBV) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∀ {M Z : ℕ} [NeZero M] {x y : ℝ} {A : Finset (ZMod M)}
      {G : Finset ℕ}, 3 ≤ y → y ≤ x → (∀ a ∈ A, IsUnit a) →
      Pool Z (primePool A x y) →
      (∀ g ∈ G, 1 < g ∧ Squarefree g ∧ Odd g ∧ M.Coprime g ∧
        Exceptional (primePool A x y) g ∧ M*g ≤ ⌊y ^ (1/4 : ℝ)⌋₊) →
      (∑ g ∈ G, (g : ℝ)⁻¹) * (primePool A x y).card ≤
        3 * M * (c*x / x.log^B + c*y / y.log^B) := by
  obtain ⟨c, hc, H⟩ := intervalFromWeighted weighted B hB
  refine ⟨c,hc,?_⟩
  intro M Z _ x y A G hy hyx ha hq hg
  have sub : G.image (M * ·) ⊆ Icc 1 ⌊y ^ (1/4 : ℝ)⌋₊ := by
    intro q h
    obtain ⟨g,hg',rfl⟩ := mem_image.mp h
    obtain ⟨h₁,_,_,_,_,h₂⟩ := hg g hg'
    exact mem_Icc.mpr ⟨Nat.mul_pos (NeZero.pos _) (by omega),h₂⟩
  have sx : G.image (M * ·) ⊆ Icc 1 ⌊x ^ (1/4 : ℝ)⌋₊ :=
    sub.trans (Icc_subset_Icc le_rfl (Nat.floor_mono
      (Real.rpow_le_rpow (by linarith) hyx (by norm_num))))
  have hf g h := hg g h
  refine (small_finite hyx ha G ?_ hq).trans (mul_le_mul_of_nonneg_left
    (H x y (hy.trans hyx) hy _ sx sub) (by positivity))
  intro g h
  obtain ⟨a,b,c,d,e,_⟩ := hf g h
  exact ⟨a,b,c,d,e⟩

#print axioms class_bound
#print axioms small_finite
#print axioms small_reciprocal
end
end FourSelmer
