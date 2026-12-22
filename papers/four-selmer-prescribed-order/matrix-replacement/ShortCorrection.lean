import FactorMask
import BranchWeights

/-! A primitive triple may lose branch congruences at primes removed by
its content. The exact correction is supported there, not at an
arbitrary subset of the affine prime factors. -/
open Finset FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
variable {q m t a g : ℕ} {f : Factors m t} {e e' : Bits (Fin t)}

theorem correction_dvd (hg : g ≠ 0) (he : ∀ i, ¬ f.s i ∣ g → e i = e' i) :
    f.fac (e+e') ∣ g := by
  have hsub : f.part (e+e') ⊆ g.primeFactors := by
    intro p hp
    have h := (Nat.mem_primeFactors.mp (f.sub (e+e') hp)).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    refine Nat.mem_primeFactors.mpr ⟨h,?_,hg⟩
    by_contra hnd
    have H := (mem_filter.mp hi).2
    have hc : ∀ x : Bit, x+x = 0 := by decide
    rw [Pi.add_apply,he i hnd,hc] at H
    exact zero_ne_one H
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd g)

lemma correction_size (hg : 0 < g) (he : ∀ i, ¬ f.s i ∣ g → e i = e' i)
    (hl : g^2 < 2*a) : 0 < f.fac (e+e') ∧ f.fac (e+e')^2 < 2*a := by
  have hd := correction_dvd hg.ne' he
  exact ⟨Nat.pos_of_dvd_of_pos hd hg,(Nat.pow_le_pow_left (Nat.le_of_dvd hg hd) _).trans_lt hl⟩

lemma correction_zero (hp : m.Prime) (hg : 0 < g) (hl : g < m)
    (he : ∀ i, ¬ f.s i ∣ g → e i = e' i) : f.fac (e+e') = 1 := by
  have hb := Nat.le_of_dvd hg (correction_dvd hg.ne' he)
  exact (Nat.dvd_prime hp).mp (f.dvd _) |>.resolve_right (hb.trans_lt hl).ne

lemma combine (f : Factors m t) (e e' : Bits (Fin t)) (hc : m.Coprime q) :
    walsh e (f.col q) * jac q (f.fac e') = jac q (f.fac (e+e')) := by
  rw [← f.expansion e' hc,←f.expansion (e+e') hc,walsh_swap (e+e'),walsh_add,
    walsh_swap (f.col q) e,walsh_swap (f.col q) e']

/-- Compare a prescribed column factor against the branch valuations of
the chosen primitive numerator. The valuation formula for the split
norm product is a separate arithmetic input. -/
theorem corrected_sign {T : ℂ} {δ : ZMod q} {x : ℤ × ℤ}
    (hc : m.Coprime q) (f : Factors m t) (e e' : Bits (Fin t))
    (hT : T = numerator q δ x * jac q (f.fac e')) :
    walsh e (f.col q) * T = jac q (f.fac (e+e')) * numerator q δ x := by
  rw [hT,←combine f e e' hc]
  ring

/-- The same sign can be written by multiplying the numerator by D*. -/
theorem scale_char [Fact q.Prime] (D : ℕ) (δ : ZMod q) (x : ℤ × ℤ) :
    jac q D * numerator q δ x =
      chi q (D * ((plane q x).1 + δ * (plane q x).2)) := by
  rw [jac,←symbol_res,numerator,ch_eq,ch_eq,ch_eq,Int.cast_natCast,map_mul,Int.cast_mul]

#print axioms correction_size
#print axioms correction_zero
#print axioms corrected_sign
#print axioms scale_char
end
end FourSelmer.NormGrid
