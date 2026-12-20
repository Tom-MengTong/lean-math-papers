module

public import CasselsArithmetic.ResiduePairRoot
public import CasselsArithmetic.ResiduePairInvariant

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ResiduePair
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [ppr : Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "G" => AbsoluteGaloisGroup R
local notation "U" => KummerCoeff R 2
local notation "C" => Z1 G U

variable {s t : AbsoluteGaloisGroup ℚ_[p]} {a : ℕ}
variable (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])

theorem local_fixed {u : Closure} (e : u^2 = (a:Closure)) (b : Generator (p := p) t)
    (h : 2 < p) (n : p.Coprime a) :
    absoluteGaloisGroupMap τ t u = u ↔ IsSquare (a:ZMod p) := by
  have sq : (τ u)^2 = algebraMap R (SeparableClosure R) (a:R) := by
    rw [← map_pow,e,map_natCast,map_natCast]
  have z : ‖(a:R)‖ = 1 := nat_norm n
  have f : (a:R) ≠ 0 := norm_pos_iff.mp (by rw [z]; exact zero_lt_one)
  have l : (2:ℤ) ∣ (a:R).valuation := by rw [Trace.unit_val z];exact dvd_zero _
  have k := root_square b h f sq l
  erw [← τ.injective.eq_iff,absoluteGaloisGroupMap_commutes τ t u,k]
  have y : PadicInt.toZMod (a:ℤ_[p]) ≠ 0 := by rw [map_natCast];exact nz ppr.out n
  simpa only [PadicInt.coe_natCast,map_natCast] using unit_square h y

theorem prime_read (b : Generator (p := p) t) (h : 2 < p) (n : p.Coprime a) :
    Mixed.Reads (absoluteGaloisGroupMap τ t) a (nb p a) := by
  obtain ⟨d,r⟩ := Mixed.Reads.exists_bit (show absoluteGaloisGroupMap τ t (a:Closure) = a by simp)
  obtain ⟨z,e,f⟩ := r
  have na : a ≠ 0 := fun t => ppr.out.coprime_iff_not_dvd.mp n (t ▸ dvd_zero _)
  have nz : z ≠ 0 := by
    intro ez
    have m : (a:Closure) ≠ 0 := by exact_mod_cast na
    exact m (e.symm.trans (by simp [ez]))
  have eq : d = nb p a := by
    apply two_ext (by rw [Nat.card_eq_fintype_card,ZMod.card])
    rw [nb_zero,← local_fixed τ e b h n,f]
    rcases binary d with rfl|rfl
    · simp
    simp
    intro q
    exact nz (by linear_combination -q/2)
  exact ⟨z,e,eq ▸ f⟩

theorem quiet {u : Closure} (e : u^2 = (a:Closure)) (h : 2 < p) (n : p.Coprime a)
    (m : s ∈ inert R) : absoluteGaloisGroupMap τ s u = u := by
  have sq : (τ u)^2 = algebraMap R (SeparableClosure R) (a:R) := by
    rw [← map_pow,e,map_natCast,map_natCast]
  have z : ‖(a:R)‖ = 1 := nat_norm n
  have f : (a:R) ≠ 0 := norm_pos_iff.mp (by rw [z]; exact zero_lt_one)
  have l : (2:ℤ) ∣ (a:R).valuation := by rw [Trace.unit_val z];exact dvd_zero _
  erw [← τ.injective.eq_iff,absoluteGaloisGroupMap_commutes τ s u]
  exact root_silent h f sq l _ m

theorem twist_sign {u : Closure} (e : u^2 = (a:Closure)) (h : 2 < p) (n : Squarefree a)
    (l : p ∣ a) (k : Tame (p := p) s) : absoluteGaloisGroupMap τ s u = -u := by
  have sq : (τ u)^2 = algebraMap R (SeparableClosure R) (a:R) := by
    rw [← map_pow,e,map_natCast,map_natCast]
  have f : (a:R) ≠ 0 := by exact_mod_cast n.ne_zero
  have v : (a:R).valuation = 1 := by
    rw [Padic.valuation_natCast,← Nat.factorization_def _ ppr.out,
      Nat.factorization_eq_one_of_squarefree n ppr.out l]
    rfl
  have ne : absoluteGaloisGroupMap τ s u ≠ u := by
    erw [ne_eq,← τ.injective.eq_iff,absoluteGaloisGroupMap_commutes τ s u,root_valuation k h f sq,v]
    decide
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show (absoluteGaloisGroupMap τ s u)^2 = u^2 by rw [← map_pow,e,map_natCast])).resolve_left ne

end ResiduePair
end
end CasselsRelations.Arith
