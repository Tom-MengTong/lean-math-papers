import XHCover

/-! The first coordinate is the actual pure dimension. The second is
the nullity of the full geometric test, less the two rational directions.
This definition does not refer to the four-Selmer image. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick

def fullIndex (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p d : ℕ) : ℕ × ℕ :=
  ((realRow (rational τ σ) ν l k p d).r,
    if _ : (model ν l k p d).IsElliptic then
      Nat.log 2 (Nat.card (fullNull τ σ ν l k p d)) - 2
    else 0)

private lemma log_times_four (n : ℕ) : Nat.log 2 (4*n) - 2 = Nat.log 2 n := by
  by_cases e : n = 0
  · simp [e]
  rw [show 4*n = n*2*2 by omega,Nat.log_mul_base (by decide : 1 < 2)
    (show n*2 ≠ 0 by omega),Nat.log_mul_base (by decide) e]
  omega

variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} [(model ν l k p (twist m)).IsElliptic]
    (z : Scope P Q l k h) (hm : m ∈ tuples (n+1) Q)
    (s : RowSize l k p (twist m)) (R : LinkedRow l k p m)
    (L : LocalL τ σ ν l k p m)
include z hm s R L

theorem fullIndex_eq :
    fullIndex τ σ ν l k p (twist m) = dimensions τ σ ν l k p (twist m) := by
  apply Prod.ext
  · exact ((actual_dimension z hm s R).2.mp L).symm
  have C := LocalL.covered L z.pool hm
  rw [fullIndex,dimensions,dite_eq_left (s.nonsingular ν),dite_eq_left (s.nonsingular ν)]
  exact (congrArg (fun n => Nat.log 2 n - 2) (C.null_card s)).trans (log_times_four _)

#print axioms fullIndex_eq
end FourSelmer.Pick
