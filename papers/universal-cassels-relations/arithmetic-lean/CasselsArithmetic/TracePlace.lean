module

public import CasselsArithmetic.TraceScalar

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]

theorem row_ne {r : Row} {K : Type} [Field K] [CharZero K] (n : r.N ≠ 0)
    {u : K} (e : u^2 = 5) : rowVal r u ≠ 0 := by
  apply left_ne_zero_of_mul (b := rowVal r (-u))
  rw [abs_norm _ e]
  exact_mod_cast n

def side (u : R) (r : Row) : F := ((rowVal r u).valuation : F)

theorem sides {r : Row} (n : r.N ≠ 0) {u : R} (e : u^2 = 5) :
    side u r + side (-u) r = parity p r.N := by
  rw [side,side,← Int.cast_add,← Padic.valuation_mul (row_ne n e)
    (row_ne n ((neg_sq u).trans e)),abs_norm _ e,padic]

theorem val_prod {f : J → R} (n : ∀ i, f i ≠ 0) :
    (∏ i, f i).valuation = ∑ i, (f i).valuation := by
  suffices t : ∀ S : Finset J, (∏ i ∈ S, f i).valuation = ∑ i ∈ S, (f i).valuation from t _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [Padic.valuation_one]
  | @insert i S h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,Padic.valuation_mul (n i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => n j),ih]

theorem sq_even (x : R) : ((x^2).valuation : F) = 0 := by
  rw [Padic.valuation_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,
    show (2:F) = 0 by decide,zero_mul]

theorem v_product {z x y : R} (i : z^2 = x*y) (nx : x ≠ 0) (ny : y ≠ 0) :
    (x.valuation:F) = (y.valuation:F) := by
  have e := sq_even z
  rw [i,Padic.valuation_mul nx ny,Int.cast_add] at e
  exact add_right_cancel (e.trans (twice (y.valuation:F)).symm)

theorem Data.read_local (t : Data b) (n : ∀ i, (b i).N ≠ 0)
    {u : R} (e : u^2 = 5) :
    parity p t.C = ∑ i, side u (b i) := by
  have h : (t.C:R) ≠ 0 := by exact_mod_cast t.cp.ne'
  have v := v_product (t.field e) (mul_ne_zero (by norm_num) h)
    (Finset.prod_ne_zero_iff.mpr fun i _ => row_ne (n i) e)
  rw [val_prod (fun i => row_ne (n i) e),Int.cast_sum,
    Padic.valuation_mul (by norm_num) h,Int.cast_add,padic] at v
  have w : ((4:R).valuation:F) = 0 := by
    rw [show (4:R) = 2^2 by norm_num,sq_even]
  rw [w,zero_add] at v
  exact v

theorem same_side (t : Data b) (n : ∀ i, (b i).N ≠ 0)
    {u : R} (e : u^2 = 5) : (∑ i, side u (b i)) = ∑ i, side (-u) (b i) := by
  rw [← t.read_local n e,← t.read_local n ((neg_sq u).trans e)]

end Trace
end
end CasselsRelations.Arith
