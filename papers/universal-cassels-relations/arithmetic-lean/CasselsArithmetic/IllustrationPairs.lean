module

public import CasselsArithmetic.IllustrationGaps

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Illustration
open Primes CasselsRelations.Frame SquareTest MainResult
variable {rs : List Row} {d : ℕ}
set_option maxHeartbeats 475000
set_option synthInstance.maxHeartbeats 45000

structure PairInput (rs : List Row) (d : ℕ) : Prop where
  pos : 0 < rs.length
  good : ∀ r ∈ rs, Certified r d
  residue : d ≡ 13 [MOD 40]

variable (a : PairInput rs d)

theorem pair_input (a : PairInput rs d) : Paper.Input (xs rs) (ys rs) d := by
  refine Paper.input (fun i => ?_) a.residue
  have v := a.good _ (List.get_mem rs i)
  exact ⟨v.primitive,v.unit10,v.evenY,fun p hp z => (v.atN p hp z).2,
    fun p hp z => (v.atW p hp z).2⟩

def pairFamily (a : PairInput rs d) :
    ListData (Paper.old (pair_input a)) rs.get Paper.five chosenPlaces :=
  ⟨⟨0,a.pos⟩,Paper.five_sq,fun i => a.good _ (List.get_mem rs i),
    fun i => Paper.cover (pair_input a) i, Paper.lifts _ _ _⟩

theorem data_one : PairInput Examples.first 293 :=
  ⟨by decide,Examples.local_bits.2.1,Examples.local_bits.1⟩

theorem data_two : PairInput Examples.second (11*113*271) :=
  ⟨by decide,Examples.local_bits.2.2.2,Examples.local_bits.2.2.1⟩

/-- Agreement on every plane and disagreement in dimension four,
with the fixed progression in Section 5.1. -/
theorem first_witness :
    Failures (pairFamily data_one) 2 1 = ∅ ∧
      (Failures (pairFamily data_one) 4 1).Infinite := by
  have v := products (pairFamily data_one) 1
  exact ⟨v.1.mpr gap_one.1, v.2.2.2.2 gap_one.1 gap_one.2⟩

/-- Equal norms do not force agreement on planes in Section 5.2. -/
theorem second_witness :
    SquareTest.norms Examples.second.get 1 ∧ (Failures (pairFamily data_two) 2 1).Infinite :=
  ⟨gap_two.1,(products (pairFamily data_two) 1).2.2.2.1 gap_two.2⟩

end Illustration
end
end CasselsRelations.Arith
