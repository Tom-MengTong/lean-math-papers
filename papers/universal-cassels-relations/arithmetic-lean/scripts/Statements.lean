import CasselsArithmetic

/- Read the statements of the main theorems and the definitions of the
tests. Run with 'lake env lean scripts/Statements.lean' in arithmetic-lean
after building. No declarations in this file are used by the library. -/
open CasselsRelations.Arith

-- Integer input, unit class and actual set of variable twists
#print Paper.Allowed
#print Paper.Input
#check Paper.admissible
#print SquareTest.norms
#print SquareTest.middle
#print SquareTest.last
#print SquareTest.fieldOf

-- The common space and the cochain readings
#print Atlas.Pure
#print Statement.V
#print Correction.Rule
#print DescentTwo.ByLifts
#check Correction.evaluate
#check DescentTwo.descent
#check Statement.cochain
#check Statement.surjective
#check Statement.sum
#check Statement.alternating
#check Statement.independence
#check Outcome.exact_on_selmer
#check Outcome.radical

-- Theorem 1.1, first in terms of Q/Z-valued cochain sums and then
-- in terms of kernels of the linear map on coefficients
#print Conclusion.Values
#print Conclusion.Holds
#print Conclusion.Only
#print Conclusion.Fail
#check Conclusion.well_defined
#check Conclusion.universal
#check Conclusion.planes
#check Conclusion.fixed_dimension
#print Statement.across
#check Statement.tests
#check Statement.intersections
#check Statement.every

-- Theorem 1.2
#check Statement.simultaneous
#check Statement.all_forms

-- The exact sequence, the individual restrictions and the prescription
#check Domain.exact_sequence
#check ScalarForm.sequence
#check ScalarForm.dimension
#check ScalarForm.opposite
#check Domain.left
#check Domain.mixed
#check Domain.quotient
#check Domain.table_tests
#print MainResult.Choices
#print Statement.Fits
#check Statement.prescribe
#check Coordinate.adapted
#check RankResult.first_factor
#check RankResult.sizes
#check RankResult.formula
#check RankResult.upper
#check RankResult.cross_sharp
#check RankResult.quotient_sharp

-- Fixed dimension and ranks of a single combination, Corollary 4.3
#print Ranks.atRank
#print Ranks.permitted
#check Ranks.classification

-- Examples and sharp dimensions
#check Illustration.first_witness
#check Illustration.second_witness
#print Illustration.Minimum
#check Illustration.minimum42
#check Illustration.minimum76
#print Geometric.Distinct
#check Geometric.first
#check Geometric.second
#check Geometric.forty_two
#check Geometric.seventy_six
