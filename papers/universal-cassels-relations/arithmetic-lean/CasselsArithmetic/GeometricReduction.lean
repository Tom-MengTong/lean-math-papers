module

public import CasselsArithmetic.GeometricRatio

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti
namespace Geometric
variable {p d : ℕ} [hp : Fact p.Prime] {r : Row}
set_option maxHeartbeats 345000

theorem w_zero : (r.W : ZMod p) = 0 ↔ p ∣ r.W.natAbs := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

theorem two (h : 5 < p) : (2 : ZMod p) ≠ 0 := by
  have ne := mt (ZMod.natCast_eq_zero_iff 2 p).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  simpa using ne

theorem five (h : 5 < p) : (5 : ZMod p) ≠ 0 := by
  have ne := mt (ZMod.natCast_eq_zero_iff 5 p).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) h)
  simpa using ne

theorem divides (r : Row) (h : 5 < p) :
    (p : ℤ) ∣ bot r ↔ p ∈ r.bad := by
  have u : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num]
    exact pow_ne_zero _ (two h)
  have v : (256 : ZMod p) ≠ 0 := by
    rw [show (256 : ZMod p) = 2^8 by norm_num]
    exact pow_ne_zero _ (two h)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Row.bad,Set.mem_ofPred_eq,hp.out,true_and,hp.out.dvd_mul,bot,b,c,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,mul_eq_zero,
    pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0),pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0),
    u,v,five h,false_or,w_zero,ZMod.natCast_eq_zero_iff]

theorem valid (cr : Certified r d) (v : p ∈ r.bad) : 5 < p ∧ (r.a : ZMod p) ≠ 0 := by
  rcases v.1.dvd_mul.mp v.2 with n|w
  · have f := cr.atN p v.1 n
    exact ⟨f.1,fun e => f.2 (by simp [e])⟩
  have g := cr.atW p v.1 w
  exact ⟨g.1,fun e => g.2 (by simp [e])⟩

end Geometric
end
end CasselsRelations.Arith
