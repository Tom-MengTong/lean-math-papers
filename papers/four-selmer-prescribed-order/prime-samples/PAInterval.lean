import PoolLimit
import Affine

/-!
A reduced progression and one of its refinements modulo the square
of a fresh prime. The discrepancy is for the same two endpoints.
This makes the term involving the total prime count cancel exactly.
-/
open Finset Real Filter Topology BombieriVinogradov
namespace FourSelmer.PrimeSample
noncomputable section
variable {M : ℕ} {x : ℝ}

def cell (a : ZMod M) (x : ℝ) : Finset ℕ := primePool {a} x (x/2)

theorem in_cell (a : ZMod M) (x : ℝ) (p : ℕ) :
    p ∈ cell a x ↔ p.Prime ∧ x/2 < p ∧ (p:ℝ) ≤ x ∧ (p:ZMod M) = a := by
  rw [cell,mem_primePool,mem_singleton]

def dev (x : ℝ) (m : ℕ) := discrepancy x (x/2) m

lemma dev_bound {q : ℕ} [NeZero q] (x : ℝ) (u : (ZMod q)ˣ) :
    |((Real.primeCountingZMod x q u : ℝ) - Real.primeCountingZMod (x/2) q u) -
      (_root_.pi x - _root_.pi (x/2))/q.totient| ≤ dev x q := by
  let f := fun a : (ZMod q)ˣ =>
    |((Real.primeCountingZMod x q a : ℝ) - Real.primeCountingZMod (x/2) q a) -
      (_root_.pi x - _root_.pi (x/2))/q.totient|
  exact le_ciSup (Set.finite_range f).bddAbove u

lemma dev_nonneg (x : ℝ) {q : ℕ} (hq : 1 ≤ q) : 0 ≤ dev x q := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  exact (abs_nonneg _).trans (dev_bound x (1 : (ZMod q)ˣ))

private lemma count (y : ℝ) (a : ZMod M) :
    Real.primeCountingZMod y M a = ((upto y).filter fun p : ℕ => (p : ZMod M) = a).card := by
  rw [Real.primeCountingZMod,← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext p
  simp [mem_upto,and_assoc,and_comm]

lemma range_count (hx : 0 ≤ x) (a : ZMod M) :
    (cell a x).card = Real.primeCountingZMod x M a - Real.primeCountingZMod (x/2) M a := by
  rw [count,count,←card_sdiff_of_subset]
  · congr 1
    ext p
    simp only [in_cell,Finset.mem_sdiff,Finset.mem_filter,mem_upto]
    grind only
  intro p hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨h3,h4⟩ := (mem_upto _ _).mp h1
  exact mem_filter.mpr ⟨(mem_upto _ _).mpr ⟨h3,h4.trans (half_le_self hx)⟩,h2⟩

variable [NeZero M]

lemma centered (hx : 0 ≤ x) (a : ZMod M) (ha : IsUnit a) :
    |((cell a x).card:ℝ) - (_root_.pi x - _root_.pi (x/2))/M.totient| ≤ dev x M := by
  have le : Real.primeCountingZMod (x/2) M a ≤ Real.primeCountingZMod x M a := by
    rw [count,count]
    refine card_le_card ?_
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨h3,h4⟩ := (mem_upto _ _).mp h1
    exact mem_filter.mpr ⟨(mem_upto _ _).mpr ⟨h3,h4.trans (half_le_self hx)⟩,h2⟩
  rw [range_count hx,Nat.cast_sub le]
  obtain ⟨u,rfl⟩ := ha
  exact dev_bound x u

lemma refine_cost (hx : 0 ≤ x) (a : ZMod M) (ha : IsUnit a)
    {q : ℕ} (hq : q.Prime) (hc : M.Coprime q) (b : ZMod (M*(q*q))) (hb : IsUnit b) :
    ((cell b x).card:ℝ) ≤ ((cell a x).card + dev x M)/(q*(q-1:ℝ)) + dev x (M*(q*q)) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have h := (abs_le.mp (centered hx b hb)).2
  have g := (abs_le.mp (centered hx a ha)).1
  have t : ((M*(q*q)).totient:ℝ) = (M.totient:ℝ)*(q*(q-1:ℝ)) := by
    rw [Nat.totient_mul (hc.mul_right hc),←sq,Nat.totient_prime_pow hq (by decide)]
    norm_num [Nat.cast_sub hq.one_le]
  rw [t,div_mul_eq_div_div] at h
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hh := div_le_div_of_nonneg_right (show
    (_root_.pi x - _root_.pi (x/2))/M.totient ≤ (cell a x).card + dev x M by linarith)
    (mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr hp))
  linarith

#print axioms refine_cost
end
end FourSelmer.PrimeSample
