module

public import CasselsArithmetic.UnitTests
public import CasselsArithmetic.SplitDivisor

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}
variable {u : ℚ_[p]} (e : u^2 = 5) (odd : 2 < p) (np : p ≠ 5) (out : ¬ p ∣ D)
  (c : Certified r o.d) (s : Admissible o D) (cv : covered o r)

include odd np e in
theorem basic_units :
    ‖(2:R)‖ = 1 ∧ ‖u‖ = 1 ∧ ‖10+2*u‖ = 1 := by
  have a : ‖(2:R)‖ = 1 := by
    simpa using nat_norm ((Nat.coprime_primes (Fact.out : p.Prime) (by decide : Nat.Prime 2)).mpr
      (by omega))
  have b : ‖u‖ = 1 := by
    have z := congrArg (fun x : R => ‖x‖) e
    rw [norm_pow,five_norm np] at z
    nlinarith [norm_nonneg u]
  have h : ‖(10:R)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 10
  have norm2 : ‖2*u‖ = 1 := by rw [norm_mul,a,b,one_mul]
  have le : ‖10+2*u‖ ≤ 1 := (Padic.nonarchimedean _ _).trans (max_le h norm2.le)
  have sub : ‖10-2*u‖ ≤ 1 := (max_sub _ _).trans (max_le h norm2.le)
  have t : ‖10+2*u‖ * ‖10-2*u‖ = 1 := by
    rw [← norm_mul,show (10+2*u)*(10-2*u) = (2:R)^4*5 by linear_combination -4*e,
      norm_mul,norm_pow,a,five_norm np,one_pow,one_mul]
  exact ⟨a,b,le_antisymm le (t.symm.le.trans (mul_le_of_le_one_right (norm_nonneg _) sub))⟩

include odd np out e in
theorem split_sizes (r : Row) :
    ‖targetX r D u‖ ≤ 1 ∧ EvenVal (targetX r D u) ∧
      ‖targetX r D u-targetX r D (-u)‖ = ‖(r.W:R)‖^2 ∧
      ‖targetX r D u-(coeffA r D:R)‖ = ‖(r.W:R)‖^2 := by
  have d := nat_norm ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr out)
  obtain ⟨a,b,t⟩ := basic_units e odd np
  have w : ‖(r.A:R)+u*r.B‖ ≤ 1 := by
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_mul,b,one_mul]
    exact max_le (Padic.norm_int_le_one _) (Padic.norm_int_le_one _)
  have val : ‖targetX r D u‖ = ‖(r.A:R)+u*r.B‖^2 := by
    rw [target_factor r D u e,norm_mul,norm_mul,norm_pow,d,t,one_mul,one_mul]
  refine ⟨val.le.trans (pow_le_one₀ (norm_nonneg _) w),⟨_,val⟩,?_,?_⟩
  · rw [show targetX r D u - targetX r D (-u) = 2^2*u*(r.W:R)^2*D by unfold targetX;ring]
    simp only [norm_mul,norm_pow,a,b,d,one_pow,one_mul,mul_one]
  rw [targetX,add_sub_cancel_left]
  simp only [norm_mul,norm_pow,a,b,d,one_mul,mul_one]

include odd np out e c s cv in
theorem node_test (t : ‖targetX r D u-targetX r D (-u)‖ < 1) :
    ‖(coeffA r D:R)‖ = 1 ∧ ¬IsSquare (coeffA r D:R) ∧
      ‖targetX r D u-(coeffA r D:R)‖ < 1 := by
  obtain ⟨_,_,q,w⟩ := split_sizes e odd np out r
  rw [q] at t
  have pr : p.Prime := Fact.out
  have dvd : p ∣ r.W.natAbs := by
    by_contra n
    rw [int_norm (pr.coprime_iff_not_dvd.mpr n),one_pow] at t
    exact lt_irrefl _ t
  have eq : (D:ZMod p) = o.d :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (s.2.2.of_dvd (cv p pr (Or.inl dvd)))
  have a := nonsquare_int (a := r.a * D) odd (by
    rw [Int.cast_mul,Int.cast_natCast,eq]; simpa only [Int.cast_mul,Int.cast_natCast] using (c.atW p pr dvd).2)
  rw [Int.cast_mul,Int.cast_natCast] at a
  rw [w,coeffA]
  push_cast
  exact ⟨a.1,a.2,t⟩
end
end CasselsRelations.Arith
