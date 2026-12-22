import XDSpan

/-! In the opposite direction to the root construction, unit tests
at all the factors of N impose exactly the zero column sum. -/
open Finset
noncomputable section
namespace FourSelmer.Local
variable {N : ℕ} {T : Finset ℕ}

theorem column_condition (hN : Odd N) (h : ∀ q ∈ T, q % 4 = 1)
    (hc : (modulus T).Coprime N)
    (hv : ∀ r ∈ N.primeFactors, jacobiSym (modulus T:ℤ) r = 1) :
    ∑ q ∈ T, column N.primeFactors q = 0 := by
  ext r
  change (∑ q ∈ T, (column N.primeFactors q : ℕ → F₂)) r = (0 : ℕ → F₂) r
  rw [Finset.sum_apply,Pi.zero_apply]
  by_cases hr : r ∈ N.primeFactors
  · obtain ⟨_,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have hh : Odd r := by
      rw [←Nat.not_even_iff_odd,Nat.even_iff]
      intro he
      have hz := Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_iff_mod_eq_zero.mpr he).trans hd)
      exact one_ne_zero ((Nat.odd_iff.mp hN).symm.trans hz)
    have v := (sign_zero _).mp ((sign_product (hc.of_dvd_right hd)).symm.trans (hv r hr))
    refine Eq.trans ?_ v
    refine sum_congr rfl fun q hq => ?_
    rw [column,ite_eq_left hr,bit,bit,jacobiSym.quadratic_reciprocity_one_mod_four (h q hq) hh]
  exact sum_eq_zero fun _ _ => by simp [column,hr]

#print axioms column_condition
end FourSelmer.Local
