import OddSign
import PolarJac

/-! The complete finite-place contribution of a positive integer away
from the target. In particular this applies to a nonsquarefree denominator. -/
open FourSelmer.NormGrid FourSelmer.Short
noncomputable section
namespace FourSelmer.Place
variable {p q n : ℕ} [Fact p.Prime]

lemma H_target_nat (hp : p ≠ 2) (hn : ¬p ∣ n) :
    H p n p = jac p n := by
  have hv : PadicInt.toZMod (n:ℤ_[p]) ≠ 0 := by
    rw [map_natCast,Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact hn
  simpa only [PadicInt.coe_natCast,map_natCast,chi_nat] using H_target hp hv

lemma H_units_nat (hp : p ≠ 2) (hn : ¬p ∣ n) (hq : ¬p ∣ q) :
    H p n q = 1 := by
  have hv : PadicInt.toZMod (n:ℤ_[p]) ≠ 0 := by
    rw [map_natCast,Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact hn
  simpa only [PadicInt.coe_natCast] using H_unit_nat hp hv hq

lemma H_pow (x : ℚ_[p]) {y : ℚ_[p]} (hy : y ≠ 0) (n : ℕ) :
    H p (x^n) y = (H p x y)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,H_square_left one_ne_zero hy (by exact ⟨1, by simp⟩)]
  | succ n ih => rw [pow_succ,pow_succ,H_mul,ih]

lemma H_natural (hp : p ≠ 2) (hq : q % 4 = 1) (hc : ¬ p ∣ q) (hn : n ≠ 0) :
    H p n q = jac q p ^ n.factorization p := by
  have pp : p.Prime := Fact.out
  have he : n = p^n.factorization p * (n / p^n.factorization p) :=
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hrec : jac p q = jac q p := by
    unfold jac symbol
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hq (pp.odd_of_ne_two hp)]
  have hz : (q:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  conv_lhs => rw [he,Nat.cast_mul,Nat.cast_pow]
  rw [H_mul,H_pow _ hz,H_comm (p:ℚ_[p]),H_target_nat hp hc,hrec,
    H_units_nat hp (Nat.not_dvd_ordCompl pp hn) hc,mul_one]

lemma H_free (hp : p ≠ 2) (hq : q % 4 = 1) (hc : ¬p ∣ q) (hn : Squarefree n) :
    H p n q = if p ∈ n.primeFactors then jac q p else 1 := by
  split
  · next h =>
    rw [H_natural hp hq hc hn.ne_zero,Nat.factorization_eq_one_of_squarefree hn
      (Fact.out : p.Prime) (Nat.dvd_of_mem_primeFactors h),pow_one]
  · next h =>
    exact H_units_nat hp (fun hd => h (Nat.mem_primeFactors.mpr
      ⟨Fact.out,hd,hn.ne_zero⟩)) hc

#print axioms H_natural
#print axioms H_free
end FourSelmer.Place
