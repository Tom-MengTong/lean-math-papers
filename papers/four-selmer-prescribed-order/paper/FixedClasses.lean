import LongPeriod
import Interval

/-! The small moduli in §6. A fixed set of reduced classes is pulled back by CRT.
Nonunit residues have zero weight, so averaging the main term costs nothing. -/

open Finset
namespace FourSelmer
noncomputable section

variable {M g q : ℕ}

def upto (x : ℝ) : Finset ℕ :=
  (range (⌊x⌋₊+1)).filter fun p => p.Prime ∧ (p : ℝ) ≤ x

theorem mem_upto (x : ℝ) (p : ℕ) : p ∈ upto x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  rw [upto,mem_filter]
  exact and_iff_right_of_imp fun h =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2))

def primePool (A : Finset (ZMod M)) (x y : ℝ) :=
  (upto x \ upto y).filter fun p : ℕ => (p : ZMod M) ∈ A

theorem mem_primePool (A : Finset (ZMod M)) (x y : ℝ) (p : ℕ) :
    p ∈ primePool A x y ↔ p.Prime ∧ y < p ∧ (p : ℝ) ≤ x ∧ (p : ZMod M) ∈ A := by
  simp only [primePool,mem_filter,mem_sdiff,mem_upto]
  constructor
  · rintro ⟨⟨⟨hp,hx⟩,hn⟩,ha⟩
    exact ⟨hp,lt_of_not_ge (fun h => hn ⟨hp,h⟩),hx,ha⟩
  · rintro ⟨hp,hy,hx,ha⟩
    exact ⟨⟨⟨hp,hx⟩,fun h => hy.not_ge h.2⟩,ha⟩

private theorem class_card (x : ℝ) (a : ZMod q) :
    Real.primeCountingZMod x q a = ((upto x).filter fun p : ℕ => (p : ZMod q) = a).card := by
  rw [Real.primeCountingZMod,← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext p
  simp [mem_upto,and_assoc,and_comm]

theorem class_sum [NeZero q] (x : ℝ) (w : ZMod q → ℝ) :
    (∑ p ∈ upto x, w p) = ∑ a : ZMod q, w a * (Real.primeCountingZMod x q a : ℝ) := by
  symm
  calc
    _ = ∑ a : ZMod q, ∑ p ∈ upto x, if (p : ZMod q) = a then w a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [class_card,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by rw [sum_comm]; simp

def weight (A : Finset (ZMod M)) (hc : M.Coprime g) (x : ZMod (M*g)) : ℝ :=
  if (ZMod.chineseRemainder hc x).1 ∈ A then
    J (ZMod.chineseRemainder hc x).2.val g else 0

theorem weight_zero [NeZero M] [NeZero g] (A : Finset (ZMod M))
    (hc : M.Coprime g) (hg : 1 < g) (hs : Squarefree g) (ho : Odd g) :
    ∑ x : ZMod (M*g), weight A hc x = 0 := by
  let f : ZMod M × ZMod g → ℝ := fun x => if x.1 ∈ A then J x.2.val g else 0
  change ∑ x, f (ZMod.chineseRemainder hc x) = 0
  refine ((ZMod.chineseRemainder hc).toEquiv.sum_comp f).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun a _ => ?_
  by_cases ha : a ∈ A
  · simpa [f,ha] using jacobi_sum_zero hg hs ho
  · simp [f,ha]

theorem weight_le (A : Finset (ZMod M)) (hc : M.Coprime g) (x : ZMod (M*g)) :
    |weight A hc x| ≤ 1 := by
  unfold weight
  split_ifs
  · unfold J
    rcases jacobiSym.trichotomy ((ZMod.chineseRemainder hc x).2.val : ℤ) g with e|e|e <;>
      norm_num [e]
  · simp

theorem weight_support [NeZero g] {A : Finset (ZMod M)} (ha : ∀ a ∈ A, IsUnit a)
    (hc : M.Coprime g) (x : ZMod (M*g)) (hx : weight A hc x ≠ 0) : IsUnit x := by
  let e := ZMod.chineseRemainder hc
  unfold weight at hx
  split_ifs at hx with h
  · have h1 := ha _ h
    have h2 : IsUnit (e x).2 := by
      have hcop : (e x).2.val.Coprime g := by
        by_contra hh
        have hz : jacobiSym ((e x).2.val : ℤ) g = 0 :=
          jacobiSym.eq_zero_iff_not_coprime.mpr (by simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast,Nat.Coprime] using hh)
        exact hx (by change J (e x).2.val g = 0; simp only [J,hz,Int.cast_zero])
      simpa using (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have hp : IsUnit (e x) := Prod.isUnit_iff.mpr ⟨h1,h2⟩
    simpa using hp.map e.symm
  · exact False.elim (hx rfl)

theorem fixed_class_identity [NeZero M] [NeZero g] (A : Finset (ZMod M))
    (hc : M.Coprime g) {x y : ℝ} (hy : y ≤ x) :
    score (primePool A x y) g =
      ∑ a : ZMod (M*g), weight A hc a *
      ((Real.primeCountingZMod x (M*g) a : ℝ) - Real.primeCountingZMod y (M*g) a) := by
  have hsub : upto y ⊆ upto x := by
    intro p h
    have hp := (mem_upto y p).mp h
    exact (mem_upto x p).mpr ⟨hp.1,hp.2.trans hy⟩
  have hw (p : ℕ) : weight A hc p = if (p : ZMod M) ∈ A then J p g else 0 := by
    simp only [weight,map_natCast,Prod.fst_natCast,Prod.snd_natCast,J_residue]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← class_sum,← class_sum,← sum_sdiff_eq_sub hsub]
  simp_rw [hw]
  rw [← sum_filter]
  rfl

#print axioms weight_zero
#print axioms weight_support
#print axioms fixed_class_identity
end
end FourSelmer
