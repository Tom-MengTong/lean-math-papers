import Checks.Statement
import Integration.Verified

/-!
This is a downstream user of two separately compiled modules. None of
these applications changes an endpoint or weakens a constant. Neither
the statement module nor the proof module imports this file.
-/
set_option autoImplicit false
namespace PaperCheck

theorem gaps : PaperStatement.consecutivePrimeGaps :=
  PrimeGaps.consecutivePrimeGaps

theorem intervals : PaperStatement.primeInShortInterval :=
  PrimeGaps.primeInShortInterval

theorem differences : PaperStatement.eventuallyConsecutive :=
  PrimeGaps.eventuallyConsecutive

#print axioms gaps
#print axioms intervals
#print axioms differences

end PaperCheck
