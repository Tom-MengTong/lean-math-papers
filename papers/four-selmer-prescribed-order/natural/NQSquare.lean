import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import NPTransfer

/-! Computing the square part by a divisibility universal property.
The same fact handles both the local sieve and integer multiplicities. -/
open Finset ArithmeticFunction
noncomputable section
open scoped Classical
namespace FourSelmer.Sieve

def box (H : ℕ) := Icc 1 H
def free (H : ℕ) := (box H).filter Squarefree

@[simp] lemma card_box (H : ℕ) : (box H).card = H := by simp [box]

lemma box_mem {n H : ℕ} : n ∈ box H ↔ 0 < n ∧ n ≤ H := mem_Icc

lemma square_part {u n e : ℕ} (hu : 0 < u) (hn : Squarefree n) (he : 0 < e) :
    e^2 ∣ u^2*n ↔ e ∣ u := by
  constructor
  · intro h
    have a := (Nat.factorization_le_iff_dvd (pow_ne_zero _ he.ne')
      (mul_ne_zero (pow_ne_zero _ hu.ne') hn.ne_zero)).2 h
    rw [Nat.factorization_mul (pow_ne_zero _ hu.ne') hn.ne_zero,
      Nat.factorization_pow,Nat.factorization_pow] at a
    apply (Nat.factorization_le_iff_dvd he.ne' hu.ne').1
    intro p
    have y := a p
    simp only [Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul] at y
    have z := (Nat.squarefree_iff_factorization_le_one hn.ne_zero).mp hn p
    omega
  exact fun h => dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _

lemma unique {u v a b : ℕ} (hu : 0 < u) (hv : 0 < v)
    (ha : Squarefree a) (hb : Squarefree b) (e : u^2*a=v^2*b) : u=v ∧ a=b := by
  have f : u=v := Nat.dvd_antisymm
    ((square_part hv hb hu).mp (e ▸ dvd_mul_right (u^2) a))
    ((square_part hu ha hv).mp (e.symm ▸ dvd_mul_right (v^2) b))
  rw [←f] at e
  exact ⟨f,Nat.eq_of_mul_eq_mul_left (pow_pos hu _) e⟩

lemma free_iff {u n : ℕ} (hn : Squarefree n) : Squarefree (u^2*n) ↔ u = 1 := by
  constructor
  · intro t
    exact Nat.isUnit_iff.mp (t u (by rw [←sq];exact dvd_mul_right _ _))
  rintro rfl
  simpa using hn

lemma square_divisors {u n H : ℕ} (hu : 0 < u) (hn : Squarefree n)
    (b : u^2*n ≤ H) :
    (box (Nat.sqrt H)).filter (fun e => e^2 ∣ u^2*n) = u.divisors := by
  ext e
  rw [mem_filter,box_mem,Nat.mem_divisors]
  by_cases t : 0 < e
  · rw [square_part hu hn t]
    have a : u ≤ Nat.sqrt H :=
      Nat.le_sqrt.mpr (by rw [←sq];exact (Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero hn.ne_zero)).trans b)
    exact ⟨fun h => ⟨h.2,hu.ne'⟩,fun h => ⟨⟨t,(Nat.le_of_dvd hu h.1).trans a⟩,h.1⟩⟩
  rw [show e=0 by omega]
  simp [hu.ne']

def mob (e : ℕ) := (moebius e:ℝ)

lemma mob_norm (e : ℕ) : |mob e| ≤ 1 := by
  unfold mob
  exact_mod_cast (abs_moebius_le_one (n:=e))

lemma mob_sum (u : ℕ) : ∑ e ∈ u.divisors, mob e = if u=1 then 1 else 0 := by
  have a := congrArg (fun g : ArithmeticFunction ℤ => g u) moebius_mul_coe_zeta
  change (moebius * (zeta:ArithmeticFunction ℤ)) u = _ at a
  rw [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at a
  unfold mob
  simpa using congrArg (Int.cast (R:=ℝ)) a

theorem square_sieve {n H : ℕ} (h : n ∈ box H) :
    (if Squarefree n then (1:ℝ) else 0) =
      ∑ e ∈ box (Nat.sqrt H), if e^2 ∣ n then mob e else 0 := by
  obtain ⟨u,a,rfl,f⟩ := exists_sq_mul_squarefree n
  have b := box_mem.mp h
  have p : 0 < u := Nat.pos_of_ne_zero (fun z => by simp [z] at b)
  rw [←sum_filter,square_divisors p f b.2,mob_sum]
  simp only [free_iff f]

#print axioms square_sieve
#print axioms unique
end FourSelmer.Sieve
