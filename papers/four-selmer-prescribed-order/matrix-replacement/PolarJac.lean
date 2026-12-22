import PolarField
import ShortNorm

/-! A comparison with known parity outside 2A gives a trivial
quadratic character when the prime divisors of 2A are squares at q. -/
open Finset FourSelmer.Replace FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
variable {q A U n : ℕ} {a b : ℤ}
def jacHom (q : ℕ) : ℕ →* ℂ where
  toFun := jac q
  map_one' := jac_one q
  map_mul' a b := jac_prod a b q

lemma jac_abs (h : symbol q (-1) = 1) (x : ℤ) :
    jac q x.natAbs = symbol q x := by
  rw [jac,Int.natCast_natAbs]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx,←neg_one_mul x,symbol_mul,h,one_mul]

lemma jac_good (hp : q.Prime) (hc : ¬ q ∣ n) (hn : n ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ 2*A → jac q p = 1)
    (h : ∀ p : ℕ, p.Prime → ¬p ∣ 2*A → n.factorization p % 2 = 0) :
    jac q n = 1 := by
  have he : n = ∏ p ∈ n.primeFactors, p^n.factorization p :=
    (Nat.prod_factorization_pow_eq_self hn).symm.trans (Nat.prod_factorization_eq_prod_primeFactors _)
  change jacHom q n = _
  rw [he]
  rw [map_prod]
  refine prod_eq_one ?_
  intro p hpn
  have pp := Nat.prime_of_mem_primeFactors hpn
  rw [map_pow]
  change jac q p ^ _ = _
  by_cases ha : p ∣ 2*A
  · rw [hs p pp ha,one_pow]
  · have hcop := (hp.coprime_iff_not_dvd.mpr (show ¬ q ∣ p from
      fun h => hc (h.trans (Nat.dvd_of_mem_primeFactors hpn)))).symm
    have he : n.factorization p = 2*(n.factorization p / 2) := by
      have hv := h p pp ha
      omega
    rw [he,pow_mul,sq,jac_sq hcop,one_pow]

variable [Fact q.Prime]
lemma chi_prod (x y : ZMod q) : chi q (x*y) = chi q x * chi q y := by
  rw [ch_eq,ch_eq,ch_eq,map_mul,Int.cast_mul]
lemma chi_nat (x : ℕ) : chi q (x:ZMod q) = jac q x := by
  rw [jac,←symbol_res,Int.cast_natCast]
lemma chi_sq {x : ZMod q} (hx : x ≠ 0) : chi q x * chi q x = 1 := by
  rw [←chi_prod,←sq,ch_eq,quadraticChar_sq_one' hx,Int.cast_one]

structure Test (q A U : ℕ) (δ : ZMod q) : Prop where
  root : δ^2 = A
  two : (2 : ZMod q) ≠ 0
  unit : (U : ZMod q) ≠ 0
  neg : symbol q (-1) = 1
  split : ∀ p : ℕ, p.Prime → p ∣ 2*A → jac q p = 1

open FourSelmer.Short.Polar
variable {d d' : Local A U} (x : Reduced d) (y : Reduced d') (d₀ : Local A U)
  {δ : ZMod q} {s : ℤ}

lemma jac_polar (f : Test q A U δ) (hs : s^2 = 1) (hl : (L x y s:ZMod q) ≠ 0) :
    chi q (L x y s:ZMod q) * chi q (U:ZMod q) * jac q (mark x d₀) * jac q (mark y d₀) = 1 := by
  have hn : L x y s ≠ 0 := fun h => hl (by rw [h]; simp)
  have hu := mt (CharP.cast_eq_zero_iff (ZMod q) q U).mpr f.unit
  have hp : Nat.Prime q := Fact.out
  have hq : ¬ q ∣ (L x y s).natAbs := fun h =>
    hl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h))
  have hc : ¬ q ∣ Polar.weight x y d₀ s := by
    simp only [Polar.weight,hp.dvd_mul,hq,hu,false_or]
    exact not_or.mpr ⟨fun h => hu (h.trans (mark_dvd x d₀)),fun h => hu (h.trans (mark_dvd y d₀))⟩
  have he := jac_good hp hc (weight_ne x y d₀ hn) f.split
    (fun _ pp => Polar.even x y d₀ hs hn pp)
  rw [Polar.weight,jac_prod,jac_prod,jac_prod,jac_abs f.neg] at he
  rw [symbol_res,chi_nat]
  exact he

#print axioms jac_polar
end
end FourSelmer.NormGrid
