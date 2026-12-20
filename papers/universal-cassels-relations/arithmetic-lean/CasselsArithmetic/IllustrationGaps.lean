module

public import CasselsArithmetic.IllustrationResults
public import CasselsRelations.Examples

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Illustration
open Primes CasselsRelations.Frame SquareTest
variable {rs : List Row} {d : ℕ}
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 60000

/-- The all-ones row selects the whole list. -/
theorem all_selected (rs : List Row) : CasselsRelations.selected (fun _ : Index rs => 1) =
    Finset.univ := by simp [CasselsRelations.selected]

/-- The strict second inclusion, in the actual quadratic field. -/
theorem gap_one :
    SquareTest.middle Examples.first.get Paper.five 1 ∧
    ¬SquareTest.last Examples.first.get Paper.five 1 := by
  have sel : CasselsRelations.selected (1 : Coeff Examples.first) = Finset.univ :=
    all_selected _
  rw [oriented_iff,final_iff,sel]
  have N := Examples.first_gap.1.1
  let u := root Paper.five
  have hu : u*u = 5 := by rw [← pow_two];exact square_root Paper.five_sq
  have e : zprod Examples.first = (29,12) := by decide +kernel
  refine ⟨⟨N,?_⟩,fun h => Examples.first_gap.2 ⟨Examples.first_gap.1,h.2⟩⟩
  change IsSquare (∏ i : Index Examples.first,
    zval u ((Examples.first.get i).A,(Examples.first.get i).B))
  rw [prod_index Examples.first (fun r => zval u (r.A,r.B)),← zprod_eval u hu,e]
  refine ⟨3+2*u,?_⟩
  simp only [zval,Int.cast_ofNat]
  linear_combination -4*hu

/-- The strict first inclusion. A hypothetical square in the chosen
subfield would yield a rational-coordinate square in the quadratic algebra. -/
theorem gap_two :
    SquareTest.norms Examples.second.get 1 ∧ ¬SquareTest.middle Examples.second.get Paper.five 1 := by
  have sel : CasselsRelations.selected (1 : Coeff Examples.second) = Finset.univ :=
    all_selected _
  rw [norms_iff,oriented_iff,sel]
  refine ⟨Examples.second_gap.1,fun h => Examples.second_gap.2 ⟨h.1,?_⟩⟩
  obtain ⟨x,y,f⟩ := (product Paper.five_sq Examples.second.get).mpr h.2
  refine ⟨(x:Examples.K)+Examples.g*y,?_⟩
  have e := f Examples.g (by rw [pow_two]; exact Examples.root)
  rw [Int.cast_one,mul_one,pow_two] at e
  exact e

end Illustration
end
end CasselsRelations.Arith
