module

public import CasselsArithmetic.Residue

@[expose] public section
/-! The actual p-adic test at a split prime. The exponent of the
ramified generator is fixed by the parity of the valuation. We use
multiplication rather than division, which differs by a square. -/
namespace CasselsRelations.Arith
open Primes Finset Classical
noncomputable section
variable {J : Type} [Fintype J] {D : ℕ} {q g : J → ℕ}

/-- A is the global sign bit and C is the sign bit of the local generator. -/
def localTest (D : ℕ) (q : J → ℕ) (i : J) [Fact (q i).Prime]
    (w : J → F) (A C : F) (r : ℤ_[q i]) : Prop :=
  IsSquare ((scalar q A 0 w : ℚ_[q i]) *
    (if w i = 0 then 1 else (sign C : ℚ_[q i]) * D * (10 + 2 * (r : ℚ_[q i]))))

def unitLift (D : ℕ) (q : J → ℕ) (i : J) [Fact (q i).Prime]
    (w : J → F) (r : ℤ_[q i]) : ℤ_[q i] :=
  rest q i w * (if w i = 0 then 1 else (↑(D / q i) : ℤ_[q i]) * (10 + 2*r))

theorem separate_factor (q : J → ℕ) (i : J) (w : J → F) :
    mag q 0 w = rest q i w * (if w i = 0 then 1 else q i) := by
  simp only [mag,ite_true,one_mul,rest]
  exact (prod_erase_mul _ (fun j => if w j = 0 then 1 else q j) (mem_univ i)).symm

theorem local_strip (i : J) [Fact (q i).Prime] (dv : q i ∣ D)
    (w : J → F) (A C : F) (r : ℤ_[q i]) :
    localTest D q i w A C r ↔
      IsSquare (((sign (A + C * w i) : ℤ_[q i]) * unitLift D q i w r : ℤ_[q i]) : ℚ_[q i]) := by
  unfold localTest scalar unitLift
  rw [separate_factor q i w]
  rcases binary (w i) with e|e
  · simp [e]
  · have hn : (q i : ℚ_[q i]) ≠ 0 := by exact_mod_cast (Fact.out : (q i).Prime).ne_zero
    have eq : (D : ℚ_[q i]) = (q i : ℚ_[q i]) * ↑(D / q i) :=
      by exact_mod_cast (Nat.mul_div_cancel' dv).symm
    have cast (n : ℕ) [n.AtLeastTwo] :
        ((ofNat(n) : ℤ_[q i]) : ℚ_[q i]) = ofNat(n) := by
      simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := q i) (ofNat(n))
    conv_rhs => rw [← cancel_square _ hn]
    simp only [e,one_ne_zero,ite_false,mul_one,sign_add,PadicInt.coe_mul,PadicInt.coe_natCast,
      PadicInt.coe_intCast,PadicInt.coe_add,cast,Int.cast_mul,Int.cast_natCast,
      Nat.cast_mul,eq]
    exact iff_of_eq (congrArg IsSquare (by ring))

namespace SplitData
variable (s : SplitData D q g) (i : J) [Fact (q i).Prime] (w : J → F)
include s

omit [Fintype J] in
theorem lift_root : ∃ r : ℤ_[q i], r^2 = 5 ∧ PadicInt.toZMod r = g i := by
  have gt := s.large i
  have cop := (Nat.coprime_primes (s.pr i) (by decide : Nat.Prime 5)).mpr gt.ne'
  apply lift_square (by omega)
  · simpa [map_ofNat] using nz (s.pr i) cop
  · simpa [map_ofNat,Root,sq] using (s.root i).symm

theorem local_read (A C : F) (r : ℤ_[q i]) (hr : PadicInt.toZMod r = g i) :
    localTest D q i w A C r ↔
      eps (q i) * (A + C*w i) + nb (q i) (unitPart D q g i w) = 0 := by
  have red : PadicInt.toZMod (unitLift D q i w r) = (unitPart D q g i w : ZMod (q i)) := by
    by_cases h : w i = 0 <;> simp [unitLift,unitPart,h,Primes.diag,hr,map_ofNat]
  have nzs : (sign (A+C*w i) : ZMod (q i)) ≠ 0 := by
    unfold sign
    split <;> simp
  rw [local_strip i (s.dv i),unit_square (by have := s.large i; omega),map_mul,red,map_intCast]
  · exact signed_square (s.cop_unit i w) _
  · rw [map_mul,red,map_intCast]
    exact mul_ne_zero nzs (nz (s.pr i) (s.cop_unit i w))

theorem target_local (r : ℤ_[q i]) (hr : PadicInt.toZMod r = g i) :
    localTest D q i w 0 0 r ↔ (∑ j, Frame.readMatrix q g D i j * w j) = 0 := by
  rw [s.local_read i w _ _ r hr,s.unit_entry i w]
  simp

theorem source_local (r : ℤ_[q i]) (hr : PadicInt.toZMod r = g i) :
    localTest D q i w (Frame.dot (eps ∘ q) w) 1 r ↔
      (∑ j, Frame.readMatrix q g D j i * w j) = 0 := by
  rw [s.local_read i w _ _ r hr,s.transpose_entry i w,one_mul]

end SplitData
end
end CasselsRelations.Arith
