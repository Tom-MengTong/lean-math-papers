import PATail

/-! A uniform finite lower bound for the sifted progression.
All integers, including composite divisors, are allowed in the
upper bound for the large-square tail. -/
open Finset Real
namespace FourSelmer.PrimeSample
noncomputable section
variable {M R : ℕ} {x A : ℝ} {a : ZMod M} {l k : ℤ}

def smallPrimes (M R : ℕ) :=
  (Ioc 2 R).filter fun q => q.Prime ∧ M.Coprime q

def sifted (a : ZMod M) (x : ℝ) (l k : ℤ) : Finset ℕ :=
  (cell a x).filter fun p => Squarefree (affineValue l k p)

lemma Slice.cover (S : Slice a x A l k) (R : ℕ) :
    cell a x ⊆ (sifted a x l k ∪ (smallPrimes M R).biUnion (loss a x l k)) ∪
      (Ioc R ⌊A*x⌋₊).biUnion (loss a x l k) := by
  intro p hp
  by_cases h : Squarefree (affineValue l k p)
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨q,hq,hd⟩ := h
  have d := dvd_trans (dvd_mul_right q q) hd
  have u : M.Coprime q := Nat.Coprime.of_dvd_right d (S.cop p hp)
  have t : 2 < q := lt_of_le_of_ne hq.two_le (by
    intro e
    exact (hq.coprime_iff_not_dvd.mp u.symm) (e ▸ S.two))
  have g : p ∈ loss a x l k q := mem_filter.mpr ⟨hp,hd⟩
  rcases le_or_gt q R with he|he
  · have hq' : q ∈ smallPrimes M R := mem_filter.mpr ⟨mem_Ioc.mpr ⟨t,he⟩,hq,u⟩
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨q,hq',g⟩))
  have k' := (Nat.le_of_dvd (S.val_pos hp) d).trans (Nat.le_floor (S.top p hp))
  exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨he,k'⟩,g⟩)

lemma Slice.totals (S : Slice a x A l k) (R : ℕ) :
    ((cell a x).card:ℝ) ≤ ((sifted a x l k).card:ℝ) +
      (∑ q ∈ smallPrimes M R, ((loss a x l k q).card:ℝ)) +
      ∑ q ∈ Ioc R ⌊A*x⌋₊, ((loss a x l k q).card:ℝ) := by
  have h := (card_le_card (S.cover R)).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      card_biUnion_le))
  exact_mod_cast h

lemma Slice.big_tail (S : Slice a x A l k) (hR : 0 < R) (hx : 0 ≤ A*x) :
    (∑ q ∈ Ioc R ⌊A*x⌋₊, ((loss a x l k q).card:ℝ)) ≤ A*x/R := by
  have h (q : ℕ) (hq : q ∈ Ioc R ⌊A*x⌋₊) := (mem_Ioc.mp hq).1
  refine (sum_le_sum fun q hq => S.large hx (lt_of_le_of_lt hR (h q hq))).trans ?_
  rw [← mul_sum,← mul_one_div (A*x)]
  exact mul_le_mul_of_nonneg_left (telescope _ hR h) hx

variable [NeZero M]

def mods (M R : ℕ) := (smallPrimes M R).image fun q => M*(q*q)

lemma mod_inj (M : ℕ) [NeZero M] :
    Function.Injective (fun q : ℕ => M*(q*q)) := by
  intro q r e
  have t := Nat.eq_of_mul_eq_mul_left (NeZero.pos M) e
  nlinarith

lemma Slice.small_tail (S : Slice a x A l k) (hx : 0 ≤ x) (hR : (R:ℝ) ≤ x/2) :
    (∑ q ∈ smallPrimes M R, ((loss a x l k q).card:ℝ)) ≤
      ((cell a x).card + dev x M)/2 + ∑ t ∈ mods M R, dev x t := by
  let y : ℝ := (cell a x).card + dev x M
  have hy : 0 ≤ y := add_nonneg (Nat.cast_nonneg _) (dev_nonneg x (NeZero.pos M))
  have h (q : ℕ) (hq : q ∈ smallPrimes M R) :
      ((loss a x l k q).card:ℝ) ≤ y * cost q + dev x (M*(q*q)) := by
    obtain ⟨hq',h1,h2⟩ := mem_filter.mp hq
    rw [cost,mul_one_div]
    exact S.small hx h1 h2 ((Nat.cast_le.mpr (mem_Ioc.mp hq').2).trans hR)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,mods,sum_image (mod_inj M).injOn]
  refine add_le_add_left ?_ _
  have t := telescope (smallPrimes M R) (by decide : 0 < 2)
    (fun _ e => (mem_Ioc.mp (mem_filter.mp e).1).1)
  have b := mul_le_mul_of_nonneg_left t hy
  norm_num [mul_one_div] at b
  exact b

#print axioms Slice.totals
#print axioms Slice.small_tail
end
end FourSelmer.PrimeSample
