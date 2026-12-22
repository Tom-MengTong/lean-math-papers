import PXUnits

/-! Equal local ranks at the old finite places are sufficient.
The remaining discrepancy is the sum of one rational Hilbert symbol,
with zero at infinity because the first argument is positive. -/
noncomputable section
open CasselsRelations.Arith Classical Filter TauCeti FourSelmer.Flip
namespace FourSelmer.Signed
open Patch
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

def bit (p : Nat.Primes) (x y : ℚˣ) := pairBit (atV (fp p) x) (atV (fp p) y)

theorem bit_add (p : Nat.Primes) (x y z : ℚˣ) :
    bit p x (y*z) = bit p x y + bit p x z := by
  unfold bit atV
  rw [map_mul,v_mul,pair_comm,add_at (fp p),pair_comm (value (inc _ y)),pair_comm (value (inc _ z))]

theorem bit_off {x y : ℚˣ} {P : Finset Nat.Primes} (t : twoPrime ∈ P)
    (a : supported P x) (b : supported P y)
    (p : Nat.Primes) (v : p ∉ P) : bit p x y = 0 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact units_zero (two_away t p v) (inc ℚ_[p.val] x) (inc ℚ_[p.val] y) (a p v) (b p v)

lemma to_real (x : ℚ) : algebraMap ℚ ℝ x = (x:ℝ) := by
  simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℝ) x

theorem bit_sum {x y : ℚˣ} {P : Finset Nat.Primes} (t : twoPrime ∈ P)
    (a : supported P x) (b : supported P y) (i : 0 < (x:ℚ)) :
    ∑ p ∈ P, bit p x y = 0 := by
  have z := product P x y (bit_off t a b)
  rw [form_apply,Fintype.sum_option] at z
  have l : value (inc ℝ x) = 0 := by
    have q : 0 < algebraMap ℚ ℝ x.val := by rw [to_real]; exact_mod_cast i
    exact (scalar_zero _).mpr ⟨_,(Real.mul_self_sqrt q.le).symm⟩
  change pairBit (value (inc ℝ x)) (value (inc ℝ y)) + (∑ p : ↥P, bit p.val x y) = 0 at z
  rw [l,pair_zero,zero_add] at z
  rw [← Finset.sum_attach P]
  exact z

lemma reflected {x u v : F} (a : x = 1+u) {y : F} (b : y = 1+v) :
    x+y = u+v := by
  rw [a,b,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]

theorem equal_sum {x y z : ℚˣ} {P : Finset Nat.Primes} (t : twoPrime ∈ P)
    (a : supported P x) (b : supported P (y*z)) (i : 0 < (x:ℚ))
    (f g : Nat.Primes → F) (h : ∀ p, (f p = g p ∧ bit p x (y*z) = 0) ∨
      (f p = 1 + bit p x y ∧ g p = 1 + bit p x z)) :
    (∑ p ∈ P, f p) = ∑ p ∈ P, g p := by
  refine add_right_cancel (show (∑ p ∈ P, f p) + (∑ p ∈ P, g p) = (∑ p ∈ P, g p) + (∑ p ∈ P, g p) from ?_)
  rw [CharTwo.add_self_eq_zero,← Finset.sum_add_distrib,← bit_sum t a b i]
  apply Finset.sum_congr rfl
  intro p _
  rcases h p with ⟨e,k⟩|⟨e,k⟩
  · rw [e,k,CharTwo.add_self_eq_zero]
  rw [bit_add]
  exact reflected e k

#print axioms bit_sum
#print axioms equal_sum
end FourSelmer.Signed
