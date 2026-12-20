module

public import CasselsArithmetic.DyadicSquare

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
local notation "Z" => ℤ_[2]
local notation "R" => ℚ_[2]
variable {L : Type} [Field L] [CharZero L] [Algebra R L]
local notation "ι" => (algebraMap R L)

variable {r s : Row} {d D : ℕ}
omit [Algebra R L] in
theorem twelve_coeff (c : Certified r d) (m : D ≡ 13 [MOD 40]) :
    ∃ A B : ℤ, A ≡ 1 [ZMOD 8] ∧ B ≡ 5 [ZMOD 8] ∧
      ∀ u : L, 12-targetX r D u = 4*((A:L)-B*((1+u)/2)) := by
  let T : ℤ := r.W^2*D
  have f : halfA r*D ≡ 5*T [ZMOD 16] := by
    have b : 2 ∣ r.B := by
      have := c.evenY
      exact dvd_mul_of_dvd_right (show (2:ℤ) ∣ r.y by omega) _
    obtain ⟨x,l⟩ := b
    apply Int.modEq_iff_dvd.mpr
    refine ⟨5*r.A*x*D,?_⟩
    unfold halfA T
    have ri : r.W^2 = r.A^2 + 10*r.A*r.B + 5*r.B^2 := by unfold Row.W Row.A Row.B;ring
    rw [ri,l]
    ring
  have t : T ≡ 5 [ZMOD 8] := by
    have a := (mod8_data c m).1
    unfold Int.ModEq at *
    omega
  let H := (halfA r*D-T)/2
  have ha : 3-H ≡ 1 [ZMOD 8] := by
    unfold H
    unfold Int.ModEq at *
    omega
  have h : 2*H = halfA r*D-T := by
    unfold H
    unfold Int.ModEq at *
    omega
  refine ⟨3-H,T,ha,t,fun u => ?_⟩
  have q := congrArg (fun z : ℤ => (z:L)) h
  unfold targetX coeffA
  rw [twice_half]
  unfold T at q ⊢
  push_cast at q ⊢
  linear_combination 2*q

theorem twelve_square (c : Certified r d) (b : Certified s d) (m : D ≡ 13 [MOD 40])
    {u : L} (hu : u^2 = 5) :
    IsSquare ((12-targetX r D u)*(12-targetX s D u)) := by
  obtain ⟨A,B,a,h,t⟩ := twelve_coeff (L := L) c m
  obtain ⟨C,F,x,y,j⟩ := twelve_coeff (L := L) b m
  rw [t,j]
  have g : ((1+u)/2)^2 = (1+u)/2+1 := by linear_combination hu/4
  convert (show IsSquare ((4:L)*4) from ⟨4,rfl⟩).mul (slope_product g a h x y) using 1
  ring
end
end CasselsRelations.Arith
