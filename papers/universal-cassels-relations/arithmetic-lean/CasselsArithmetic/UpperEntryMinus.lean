module

public import CasselsArithmetic.UpperEntryFormula

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace UpperEntry
open Primes CasselsRelations.Frame ResiduePair
variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ℚ_[p]
variable {s t : AbsoluteGaloisGroup ℚ_[p]}
variable (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])

theorem minus {u : Closure} (n : u^2 = -1) :
    (τ u)^2 = algebraMap K (SeparableClosure K) (-1) := by rw [← map_pow,n];simp

theorem neg_even : (2:ℤ) ∣ (-1:K).valuation := by
  rw [Trace.unit_val (by simp : ‖(-1:K)‖ = 1)]
  exact dvd_zero _

theorem quiet_neg (h : 2 < p) (k : s ∈ inert ℚ_[p]) :
    Mixed.Reads (absoluteGaloisGroupMap τ s) (-1) 0 := by
  obtain ⟨u,n⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Closure) (by decide : 0 < 2)
  refine ⟨u,n,τ.injective ?_⟩
  erw [absoluteGaloisGroupMap_commutes τ s u,Mixed.sign_zero,one_mul]
  exact root_silent h (by norm_num) (minus τ n) neg_even s k

theorem neg_read (h : 2 < p) (b : Generator (p := p) t) :
    Mixed.Reads (absoluteGaloisGroupMap τ t) (-1) (eps p) := by
  obtain ⟨u,n⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Closure) (by decide : 0 < 2)
  refine ⟨u,n,?_⟩
  have q : absoluteGaloisGroupMap τ t u = u ↔ eps p = 0 := by
    erw [← τ.injective.eq_iff,absoluteGaloisGroupMap_commutes τ t u,root_square b h
      (by norm_num) (minus τ n) neg_even,eps_neg hp.out]
    simpa using unit_square h (u := (-1:ℤ_[p])) (by simp)
  rcases binary (eps p) with e|e
  · simp [q,e]
  have f : (absoluteGaloisGroupMap τ t u)^2 = u^2 := by rw [← map_pow,n,map_neg,map_one]
  simp [e,(sq_eq_sq_iff_eq_or_eq_neg.mp f).resolve_left (mt q.mp (by simp [e]))]

end UpperEntry
end
end CasselsRelations.Arith
