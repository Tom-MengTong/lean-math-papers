import CylinderVector
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree

/-! Prescribe the signs of the local roots at all prime divisors of U
before invoking the finite-grid lemma. -/
namespace FourSelmer.Short
open Finset
variable {A U N p : ℕ} {x y z : ℤ}

structure Local (A U : ℕ) where
  freeA : Squarefree A
  freeU : Squarefree U
  oddA : Odd A
  oddU : Odd U
  cop : Nat.Coprime A U
  ns : ¬ IsSquare A
  r : ∀ p : ℕ, ZMod p
  s : ∀ p : ℕ, ZMod p
  hr : ∀ p ∈ U.primeFactors, r p ^ 2 = A
  hs : ∀ p ∈ A.primeFactors, s p ^ 2 = U

lemma lift (N : ℕ) (r : ∀ p : ℕ, ZMod p) :
    ∃ c : ℤ, ∀ p ∈ N.primeFactors, (c : ZMod p) = r p := by
  have hn (p : ℕ) (hp : p ∈ N.primeFactors) := (Nat.prime_of_mem_primeFactors hp).ne_zero
  let t := Nat.chineseRemainderOfFinset (fun p => (r p).val) id N.primeFactors hn
    (fun _ hp _ hq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr)
  refine ⟨t.val,?_⟩
  intro p hp
  let _ : NeZero p := ⟨hn p hp⟩
  rw [Int.cast_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (t.property p hp)).trans
    (ZMod.natCast_zmod_val _)

lemma divide (hN : Squarefree N) (h : ∀ p ∈ N.primeFactors, (x:ZMod p) = 0) :
    (N:ℤ) ∣ x := by
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  have hsub : N.primeFactors ⊆ x.natAbs.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h p hp)),
      Int.natAbs_ne_zero.mpr hx⟩
  rw [Int.natCast_dvd,←Nat.prod_primeFactors_of_squarefree hN]
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)

lemma at_factor {x : ℤ} (hx : (N:ℤ) ∣ x) (hp : p ∣ N) : (x:ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans (by exact_mod_cast hp) hx)

namespace Local
variable (d : Local A U)
include d

lemma free : Squarefree (2*A*U) := by
  rw [Nat.squarefree_mul ((Nat.coprime_two_left.mpr d.oddU).mul_left d.cop),
    Nat.squarefree_mul (Nat.coprime_two_left.mpr d.oddA)]
  exact ⟨⟨Nat.prime_two.squarefree,d.freeA⟩,d.freeU⟩

/-- The chosen linear address has prescribed components on U.
All its kernel vectors solve the quadratic congruence. -/
theorem lattice : ∃ C D : ℤ, ∀ x y z : ℤ,
    (2*(A:ℤ)*U) ∣ x-C*y-D*z →
    (2*(A:ℤ)*U) ∣ x^2-A*y^2-U*z^2 ∧
    ∀ p ∈ U.primeFactors, (x : ZMod p) = d.r p * (y:ZMod p) := by
  let N := 2*A*U
  have hN : Squarefree N := d.free
  obtain ⟨C,hC⟩ := lift N (fun p => if p ∣ U then d.r p else if p ∣ A then 0 else 1)
  obtain ⟨D,hD⟩ := lift N (fun p => if p ∣ U then 0 else if p ∣ A then d.s p else 1)
  refine ⟨C,D,?_⟩
  intro x y z he
  have hdn : (N:ℤ) ∣ x-C*y-D*z := by unfold N; push_cast; exact he
  have eq (p : ℕ) (hp : p ∈ N.primeFactors) :
      (x:ZMod p) = (C:ZMod p)*y+(D:ZMod p)*z := by
    have hv := at_factor hdn (Nat.mem_primeFactors.mp hp).2.1
    rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_mul] at hv
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hv)
  have ur (p : ℕ) (hp : p ∈ U.primeFactors) : (x : ZMod p) = d.r p * (y:ZMod p) := by
    obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp hp
    have h : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pp,dvd_mul_of_dvd_right pu _,hN.ne_zero⟩
    simp only [eq p h,hC p h,hD p h,ite_eq_left pu,zero_mul,add_zero]
  refine ⟨?_,ur⟩
  suffices (N:ℤ) ∣ x^2-A*y^2-U*z^2 by unfold N at this; push_cast at this; exact this
  apply divide hN
  intro p hp
  obtain ⟨pp,hpN,_⟩ := Nat.mem_primeFactors.mp hp
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  by_cases pu : p ∣ U
  · have hu : p ∈ U.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,pu,d.freeU.ne_zero⟩
    rw [ur p hu,mul_pow,d.hr p hu,(CharP.cast_eq_zero_iff (ZMod p) p U).mpr pu]
    ring
  by_cases pa : p ∣ A
  · have ha : p ∈ A.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,pa,d.freeA.ne_zero⟩
    rw [eq p hp,hC p hp,hD p hp,ite_eq_right pu,ite_eq_right pu,ite_eq_left pa,ite_eq_left pa,zero_mul,zero_add,
      mul_pow,d.hs p ha,(CharP.cast_eq_zero_iff (ZMod p) p A).mpr pa]
    ring
  have h2 := (pp.dvd_mul.mp ((pp.dvd_mul.mp hpN).resolve_right pu)).resolve_right pa
  have he2 := (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left pp.ne_one
  subst p
  have vals (n : ℕ) (hn : ¬ 2 ∣ n) : (n:ZMod 2) = 1 := by
    have hv := mt (CharP.cast_eq_zero_iff (ZMod 2) 2 n).mp hn
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hv
  rw [eq 2 hp,hC 2 hp,hD 2 hp,ite_eq_right pu,ite_eq_right pu,ite_eq_right pa,ite_eq_right pa,vals A pa,vals U pu]
  exact (show ∀ a b : ZMod 2, (1*a+1*b)^2-1*a^2-1*b^2=0 by decide) _ _

#print axioms lattice
end Local
end FourSelmer.Short
