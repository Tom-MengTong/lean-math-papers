import NormAddress
import Columns

/-! The second expansion produces exactly a Jacobi symbol of a
divisor. Under coprimality the smaller complementary divisor costs
one extra character of the residue of the affine value. -/
open Finset FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
variable {q m t : ℕ}

def jac (q a : ℕ) : ℂ := symbol q a
lemma jac_le (q a : ℕ) : ‖jac q a‖ ≤ 1 := symbol_bound q a
lemma jac_prod (a b q : ℕ) : jac q (a*b) = jac q a * jac q b := by
  rw [jac,jac,jac,Nat.cast_mul,symbol_mul]
lemma jac_one (q : ℕ) : jac q 1 = 1 := by simp [jac,symbol,jacobiSym.one_left]
lemma jac_sq (hc : m.Coprime q) : jac q m * jac q m = 1 := by
  rcases jacobiSym.trichotomy m q with h|h|h
  · exact False.elim (symbol_nonzero hc h)
  · simp [jac,symbol,h]
  · simp [jac,symbol,h]

structure Factors (m t : ℕ) where
  free : Squarefree m
  s : Fin t ↪ ℕ
  full : univ.image s = m.primeFactors

namespace Factors
variable (f : Factors m t)
def col (q : ℕ) : Bits (Fin t) := fun j => bit (f.s j) q
def part (e : Bits (Fin t)) := (univ.filter fun i => e i = 1).image f.s
def fac (e : Bits (Fin t)) := modulus (f.part e)
lemma sub (e : Bits (Fin t)) : f.part e ⊆ m.primeFactors := by
  rw [← f.full]
  exact image_mono f.s (filter_subset _ _)
lemma dvd (e : Bits (Fin t)) : f.fac e ∣ m :=
  (prod_dvd_prod_of_subset _ _ (fun i => i) (f.sub e)).trans
    (dvd_of_eq (Nat.prod_primeFactors_of_squarefree f.free))

theorem expansion (e : Bits (Fin t)) (h : m.Coprime q) :
    walsh e (f.col q) = jac q (f.fac e) := by
  have eq : (∑ i, e i * f.col q i) = ∑ s ∈ f.part e, bit s q := by
    rw [part,sum_image f.s.injective.injOn,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases bit_zero_or_one (e i) with he|he <;> simp [he,col]
  rw [jac,symbol,fac,sign_product (h.of_dvd_left (f.dvd e)),walsh,eq]
  generalize (∑ s ∈ f.part e, bit s q) = a
  rcases bit_zero_or_one a with h|h <;> rw [h] <;> norm_num [sgn,signBit]
end Factors

def small (m g : ℕ) := min g (m/g)
def swap (m g : ℕ) := decide (m/g < g)

lemma small_dvd {g : ℕ} (hd : g ∣ m) : small m g ∣ m := by
  unfold small
  rcases le_total g (m/g) with h|h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]; exact Nat.div_dvd_of_dvd hd

lemma small_sq {g : ℕ} (hd : g ∣ m) : small m g ^ 2 ≤ m := by
  have h := Nat.mul_le_mul (min_le_left g (m/g)) (min_le_right g (m/g))
  rw [Nat.mul_div_cancel' hd] at h
  exact (sq _).trans_le h

lemma small_sign {g : ℕ} (hd : g ∣ m) (hc : m.Coprime q) :
    jac q g = (if swap m g then jac q m else 1) * jac q (small m g) := by
  by_cases H : m/g < g
  · simp only [swap,decide_eq_true H,ite_true,small,min_eq_right H.le]
    calc
      _ = (jac q g * jac q (m/g)) * jac q (m/g) := by
        rw [mul_assoc,jac_sq (hc.of_dvd_left (Nat.div_dvd_of_dvd hd)),mul_one]
      _ = _ := by rw [←jac_prod,Nat.mul_div_cancel' hd]
  · simp [swap,H,small,min_eq_left (not_lt.mp H)]

lemma affine_jac [Fact q.Prime] {l k : ℤ} {p : ℕ} (hm : (m : ℤ) = l*p+k) :
    jac q m = symbol q (l*(p%q:ℕ)+k) := by
  rw [jac,hm,←symbol_res,←symbol_res]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [←ZMod.val_natCast q p,ZMod.natCast_zmod_val]

theorem swap_expansion [Fact q.Prime] {l k : ℤ} {p : ℕ} (f : Factors m t)
    (e : Bits (Fin t)) (h : m.Coprime q) (hm : (m:ℤ) = l*p+k) :
    walsh e (f.col q) =
    (if swap m (f.fac e) then symbol q (l*(p%q:ℕ)+k) else 1) * jac q (small m (f.fac e)) := by
  rw [f.expansion e h,small_sign (f.dvd e) h,affine_jac hm]

#print axioms swap_expansion
#print axioms Factors.expansion
end
end FourSelmer.NormGrid
