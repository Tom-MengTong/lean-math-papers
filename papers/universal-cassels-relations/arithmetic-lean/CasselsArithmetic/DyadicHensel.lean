module

public import CasselsArithmetic.OddComparison

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
local notation "Z" => ℤ_[2]
local notation "R" => ℚ_[2]

open Polynomial

theorem dyadic_near (x : Z) : IsSquare (1 + 8*(x:R)) := by
  let f : Z[X] := X^2 - C (1+8*x)
  have m : ‖2*x‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr (by
    norm_num)
  have small : ‖aeval (1:Z) f‖ < ‖aeval (1:Z) f.derivative‖^2 := by
    simp only [f,map_sub,map_pow,aeval_X,aeval_C,derivative_pow,
      derivative_C,sub_zero,map_mul,one_pow]
    norm_num
    rw [← norm_mul,show (8:Z)*x = 2^2*(2*x) by ring,norm_mul,norm_pow]
    exact mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr (by norm_num)) 2) m
  obtain ⟨y,j,_⟩ := hensels_lemma small
  have h : y^2 = 1+8*x := sub_eq_zero.mp (by simpa [f] using j)
  refine ⟨y,?_⟩
  rw [← PadicInt.coe_mul,← sq,h]
  simp only [PadicInt.coe_add,PadicInt.coe_one,PadicInt.coe_mul]
  rw [show ((8:Z):R) = 8 by simpa using PadicInt.coe_natCast (p := 2) 8]

theorem dyadic_residue {x : Z} (h : PadicInt.toZModPow 3 x = 1) : IsSquare (x:R) := by
  have d : x-1 ∈ RingHom.ker (PadicInt.toZModPow 3) := by
    rw [RingHom.mem_ker,map_sub,map_one,h,sub_self]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at d
  obtain ⟨u,j⟩ := d
  convert dyadic_near u using 1
  have l := congrArg (fun y : Z => (y:R)) j
  simp only [PadicInt.coe_sub,PadicInt.coe_one,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast] at l
  push_cast at l
  linear_combination l

/-- Solve for the slope of a square on the basis 1, θ with θ² = θ+1.
The derivative is a unit, so one ordinary Hensel step applies over ℤ₂. -/
theorem slope (a b : Z) : ∃ t : Z, (1+8*a)*(t+2*t^2) = b*(1+16*t^2) := by
  let f : Z[X] := C (1+8*a) * (X+C 2*X^2) - C b * (1+C 16*X^2)
  have v : aeval b f = (1+8*a)*(b+2*b^2)-b*(1+16*b^2) := by simp [f]
  have u : aeval b f.derivative = (1+8*a)*(1+4*b)-b*(32*b) := by
    simp [f];ring
  have j : ‖aeval b f.derivative‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _) (not_lt.mp _)
    rw [small_iff,u]
    simp only [map_add,map_sub,map_mul,map_one,map_ofNat,show (8:ZMod 2)=0 by decide,
      show (4:ZMod 2)=0 by decide,show (32:ZMod 2)=0 by decide]
    simp
  have t : ‖aeval b f‖ < ‖aeval b f.derivative‖^2 := by
    rw [j,one_pow,PadicInt.norm_lt_one_iff_dvd,v]
    refine ⟨b^2+4*a*b+8*a*b^2-8*b^3,?_⟩
    push_cast;ring
  obtain ⟨y,e,_⟩ := hensels_lemma t
  exact ⟨y,sub_eq_zero.mp (by simpa [f] using e)⟩
end
end CasselsRelations.Arith
