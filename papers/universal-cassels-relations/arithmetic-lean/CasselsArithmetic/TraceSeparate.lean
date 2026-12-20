module

public import CasselsArithmetic.TraceRead

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

variable {p d : ℕ} [ppr : Fact p.Prime] {r : Row}
local notation "R" => ℚ_[p]

theorem unit_val {z : R} (e : ‖z‖ = 1) : z.valuation = 0 := by
  have n : z ≠ 0 := norm_pos_iff.mp (e.symm ▸ zero_lt_one)
  rw [Padic.norm_eq_zpow_neg_valuation n,zpow_eq_one_iff_right₀ (by positivity)
    (by exact_mod_cast ppr.out.ne_one),neg_eq_zero] at e
  exact e

theorem side_unit {u : ℤ_[p]} (k : (r.A:ZMod p)+PadicInt.toZMod u*r.B ≠ 0) :
    side (u:R) r = 0 := by
  let z : ℤ_[p] := r.A + u*r.B
  have e : PadicInt.toZMod z ≠ 0 := by simpa [z] using k
  have f := le_antisymm (PadicInt.norm_le_one z) (not_lt.mp (mt (small_iff z).mp e))
  rw [PadicInt.norm_def] at f
  have g : (z:R) = rowVal r (u:R) := by simp [z,rowVal]
  rw [g] at f
  rw [side,unit_val f,Int.cast_zero]

theorem vanish_N {u : ℤ_[p]} (e : u^2 = 5)
    (h : (r.A:ZMod p)+PadicInt.toZMod u*r.B = 0) : p ∣ r.N.natAbs := by
  have q : (PadicInt.toZMod u)^2 = 5 := by
    rw [← map_pow,e,map_ofNat]
  have t : (r.N:ZMod p) = 0 := by
    simp only [Row.N,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    linear_combination ((r.A:ZMod p) - PadicInt.toZMod u*r.B) * h + (r.B:ZMod p)^2*q
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t)

theorem separate (c : Certified r d) {u : ℤ_[p]} (e : u^2 = 5) :
    side (u:R) r =
      if (r.A:ZMod p)+PadicInt.toZMod u*r.B = 0 then parity p r.N else 0 := by
  split
  next h =>
    have l := vanish_N e h
    have gt := (c.atN p ppr.out l).1
    have n : (2:ZMod p) ≠ 0 := by
      simpa using (nz ppr.out ((Nat.coprime_primes ppr.out Nat.prime_two).mpr (by omega)))
    have f : PadicInt.toZMod u ≠ 0 := by
      intro z
      have w := nz ppr.out ((Nat.coprime_primes ppr.out (by decide : Nat.Prime 5)).mpr gt.ne')
      apply w
      simpa [z,map_ofNat] using congrArg (PadicInt.toZMod (p := p)) e.symm
    have t : (r.A:ZMod p)+PadicInt.toZMod (-u)*r.B ≠ 0 := by
      rw [map_neg]
      intro a
      apply mul_ne_zero (mul_ne_zero n f) (at_N c l).1
      linear_combination h - a
    have s := sides (Int.natAbs_ne_zero.mp c.n_ne) (coe_sq e)
    have b' := side_unit t
    rw [PadicInt.coe_neg] at b'
    rwa [b',add_zero] at s
  next h => exact side_unit h

end Trace
end
end CasselsRelations.Arith
