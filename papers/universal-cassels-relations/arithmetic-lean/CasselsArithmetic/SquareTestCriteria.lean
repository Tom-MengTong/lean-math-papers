module

public import CasselsArithmetic.SquareTestProduct

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace SquareTest
open Trace Primes CasselsRelations.Frame
variable {I : Type} [Fintype I] {g : Closure} (hg : g^2 = 5)
set_option maxHeartbeats 600000


variable {P : Type} [Fintype P] {o : Old P} {b : I → Row}

def norms (b : I → Row) (u : I → F) : Prop :=
  (∑ i, u i) = 0 ∧ IsSquare (∏ i : Pick u, ((b i.val).N:ℚ))

def middle (b : I → Row) (g : Closure) (u : I → F) : Prop :=
  norms b u ∧ IsSquare (∏ i : Pick u, rowVal (b i.val) (root g))

def last (b : I → Row) (g : Closure) (u : I → F) : Prop :=
  middle b g u ∧ IsSquare (∏ i : Pick u, |((b i.val).W:ℚ)|)

theorem integer_test {V : Type} [Fintype V] (a : V → ℤ) :
    (∃ t : ℤ, (∏ i, a i) = t^2) ↔ IsSquare (∏ i, (a i:ℚ)) := by
  rw [← Int.cast_prod,Rat.isSquare_intCast_iff]
  simp only [IsSquare,pow_two]

variable (c : ∀ i, Certified (b i) o.d) (w : ∀ i, covered o (b i))
include c w

theorem first_iff (u : I → F) : u ∈ (flag o b).J ↔ norms b u := by
  rw [norm_test c w u,← total_zero,total_eq,integer_test]
  rfl

include hg

theorem middle_iff (u : I → F) : u ∈ (flag o b).J₀ ↔ middle b g u := by
  rw [middle_test c w u,first_iff c w,product hg]
  rfl

theorem last_iff (u : I → F) : u ∈ (flag o b).J₁ ↔ last b g u := by
  rw [last_test c w u,middle_iff hg c w u,integer_test]
  simp only [Int.cast_abs,last]

end SquareTest
end
end CasselsRelations.Arith
