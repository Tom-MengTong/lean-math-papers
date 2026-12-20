module

public import CasselsArithmetic.TwoResidues

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {r : Row} {D d : ℕ}
local notation "K" => ℚ_[2]

theorem twelve (c : Certified r d) (e : D ≡ 13 [MOD 40])
    [(model (-2*coeffA r D) (coeffT r D)).IsElliptic] :
    hit (-2*coeffA r D) (coeffT r D) (3:K) := by
  obtain ⟨a,b⟩ := mod8_data c e
  let m : ℤ := 3*(9-3*(halfA r*D)+5*(r.N.natAbs*D:ℤ)^2)
  have odd : m ≡ 1 [ZMOD 8] := by
    unfold m
    unfold Int.ModEq at *
    omega
  apply (hit_iff (by norm_num : (3:K) ≠ 0)).mpr
  refine Or.inr (Or.inr ⟨12,by norm_num,⟨6,by norm_num⟩,?_⟩)
  convert (cancel_square (m:K) (show (8:K) ≠ 0 by norm_num)).mpr (square_eight odd) using 1
  unfold coeffA coeffT m
  rw [twice_half]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_sub,Int.cast_natCast,
    Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_intCast,
    Int.cast_ofNat,Rat.cast_pow]
  ring

theorem target_two (c : Certified r d) (e : D ≡ 13 [MOD 40])
    [(model (-2*coeffA r D) (coeffT r D)).IsElliptic] {z : ℤ} (nz : (z:K) ≠ 0)
    (a : atTwoTarget z) : hit (-2*coeffA r D) (coeffT r D) (z:K) := by
  have f : hit (-2*coeffA r D) (coeffT r D) (5:K) :=
    hit_five (k := 4*(r.N.natAbs:K)*D) (by unfold coeffT;push_cast;ring)
  rcases a with (u|u)|(u|u)
  · exact hit_square nz u
  · exact f.square_mul_iff nz (by simpa using u)
  · exact (twelve c e).square_mul_iff nz (by simpa using u)
  · exact (f.mul (twelve c e)).square_mul_iff nz (by simpa [mul_assoc] using u)

end
end CasselsRelations.Arith
