import RMInterval
import OGMoment

/-! A sign at a zero of the affine character is counted as a minus.
The bound accounts for that one extra residue at every prime. -/
open Finset Real FourSelmer.Diag
open scoped Classical
noncomputable section
namespace FourSelmer.Diag.Window

abbrev Mask := ∀ q : ℕ, ZMod q → Prop

def sign (E : Mask) (q : ℕ) (x : ZMod q) : ℝ := if E q x then 1 else -1

def weight (E : Mask) (z : ℝ) (q : ℕ) (x : ZMod q) := exp (z*sign E q x)

def Balanced (E : Mask) (q : ℕ) : Prop := ∀ [NeZero q],
  ∑ x : ZMod q, sign E q x = -1

variable (E : Mask) (z : ℝ)
lemma linear (q : ℕ) (x : ZMod q) :
    weight E z q x = cosh z + sign E q x * ((exp z-exp (-z))/2) := by
  rw [weight,sign,cosh_eq]
  split_ifs
  · rw [mul_one];ring
  rw [mul_neg_one];ring

lemma at_one {q : ℕ} [NeZero q] (h : Balanced E q) :
    ∑ i ∈ range q, weight E z q i ≤ ((q:ℝ)+1)*exp (z^2/2) := by
  rw [zrange]
  simp_rw [linear]
  have a : ∑ x : ZMod q, sign E q x = -1 := h
  rw [sum_add_distrib,←sum_mul,a,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq z) (by positivity))
  rw [cosh_eq]
  linarith only [exp_pos z]

/-- Removing the largest element bounds the whole correction, including
small primes. No lower bound on the primes in terms of the length. -/
lemma overhead (S : Finset ℕ) (hs : ∀ q ∈ S, 0 < q) :
    (∏ q ∈ S, ((q:ℝ)+1)) ≤ ((S.card:ℝ)+1) * modulus S := by
  unfold modulus
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S i ih =>
    have na : a ∉ S := fun h => (i a h).false
    have n : (insert a S).card ≤ a := by
      have t : insert a S ⊆ Icc 1 a := by
        intro q h
        refine mem_Icc.mpr ⟨hs q h,?_⟩
        rcases mem_insert.mp h with rfl|k
        · exact le_rfl
        exact (i q k).le
      exact (card_le_card t).trans (by simp)
    rw [card_insert_of_notMem na] at n
    have u : (S.card:ℝ)+1 ≤ a := by exact_mod_cast n
    rw [prod_insert na,card_insert_of_notMem na,Nat.cast_add,Nat.cast_one,prod_insert na,Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left (ih fun q h => hs q (mem_insert_of_mem h))
      (by positivity : 0 ≤ (a:ℝ)+1)).trans
    rw [←mul_assoc,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith only [u]

#print axioms at_one
#print axioms overhead
end FourSelmer.Diag.Window
