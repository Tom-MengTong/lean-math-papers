module

public import CasselsArithmetic.Image

@[expose] public section
/-! Checking the valuation hypotheses for both models. -/
namespace CasselsRelations.Arith
open Primes Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖

theorem nat_norm {n : ℕ} (h : p.Coprime n) : ‖(n : R)‖ = 1 := by
  have un : IsUnit (n : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [small_iff,map_natCast]
    exact nz Fact.out h
  rwa [← PadicInt.coe_natCast,← PadicInt.norm_def,← PadicInt.isUnit_iff]

theorem int_norm {z : ℤ} (h : p.Coprime z.natAbs) : ‖(z : R)‖ = 1 := by
  cases z with
  | ofNat n => exact_mod_cast nat_norm h
  | negSucc n =>
    rw [← norm_neg]
    simpa using nat_norm h

theorem norm_twist {D : ℕ} (sf : Squarefree D) (dv : p ∣ D) : ‖(D:R)‖ = δ := by
  have co := Nat.coprime_of_squarefree_mul (m := p) (n := D/p)
    (by rw [Nat.mul_div_cancel' dv]; exact sf)
  conv_lhs => rw [← Nat.mul_div_cancel' dv,Nat.cast_mul,norm_mul,nat_norm co,mul_one]

def Away (r : Row) (p : ℕ) := p.Coprime r.W.natAbs ∧ p.Coprime r.N.natAbs

theorem norm_coefficients {r : Row} {D : ℕ} (hp : 5 < p)
    (sf : Squarefree D) (dv : p ∣ D) (away : Away r p) :
    ‖(coeffA r D : R)‖ ≤ δ ∧ ‖((-2 * coeffA r D : ℚ) : R)‖ ≤ δ ∧
    ‖(coeffB r D : R)‖ = δ^2 ∧ ‖(coeffT r D : R)‖ = δ^2 := by
  have n5 : ‖(5 : R)‖ = 1 := by
    simpa using nat_norm ((Nat.coprime_primes (Fact.out : p.Prime) (by decide : Nat.Prime 5)).mpr hp.ne')
  have n2 : ‖(2 : R)‖ = 1 := by
    simpa using nat_norm ((Nat.coprime_primes (Fact.out : p.Prime) (by decide : Nat.Prime 2)).mpr (by omega))
  have n4 : ‖(4 : R)‖ = 1 := by
    rw [show (4:R) = 2^2 by norm_num,norm_pow,n2,one_pow]
  have le : ‖(r.a:R)‖ * δ ≤ δ := mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)
  unfold coeffA coeffB coeffT
  push_cast
  simp only [norm_mul,norm_pow,norm_neg,n5,n2,n4,int_norm away.1,nat_norm away.2,
    norm_twist sf dv,one_pow,one_mul,le,and_self]

theorem square_coefficients (r : Row) (D : ℕ) {g : R} (hg : g^2 = 5) :
    IsSquare (coeffB r D : R) ∧ IsSquare (coeffT r D : R) := by
  unfold coeffB coeffT
  push_cast
  rw [← hg]
  exact ⟨⟨g*(r.W:R)^2*D,by ring⟩,⟨g*(4*(r.N.natAbs:R))*D,by ring⟩⟩

variable {J : Type} [Fintype J] {D : ℕ} {q g : J → ℕ}
theorem SplitData.norm_rep (s : SplitData D q g) (w : J → F) (a : F)
    (i : J) [Fact (q i).Prime] :
    ‖(scalar q a 0 w : ℚ_[q i])‖ = if w i = 0 then 1 else ‖(q i : ℚ_[q i])‖ := by
  have nr := nat_norm (Nat.coprime_mul_iff_right.mp (s.cop_unit i w)).1
  have e : ‖(sign a : ℚ_[q i])‖ = 1 := by unfold sign; split <;> simp
  rw [scalar,Int.cast_mul,Int.cast_natCast,norm_mul,e,one_mul,separate_factor q i w,
    Nat.cast_mul,norm_mul,nr,one_mul]
  split <;> simp

end
end CasselsRelations.Arith
