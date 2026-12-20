module

public import CasselsArithmetic.MainResultFull

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MainResult
open Primes CasselsRelations.Frame Blocks42 Atlas Module
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P} {b : I → Row}
    {g : Closure} {τ : Places} (h : ListData o b g τ)
    (K : Flag (I → F)) {n r : ℕ}
set_option maxHeartbeats 240000

/-- All triples of quotient maps with these dimensions are realized. -/
def Prescribes (n r : ℕ) : Prop :=
  ∀ p : Choices K n r, Set.Infinite {m | ∃ a : Admissible o m, Gives K p (twist h a)}

/-- Complete prescription of the sum of forms via the first quotient. -/
def AllForms (d : ℕ) : Prop :=
  ∀ C : ((I → F) ⧸ K.J) →ₗ[F] Alt d, Set.Infinite {m | ∃ (a : Admissible o m)
    (f : Vec d ≃+ Pure (twist h a)),
    ∀ u x y, Atlas.phi (twist h a) u (f x) (f y) = (via K.J C u).val x y}

theorem prescribed (le : r ≤ n) (ev : Even (n-r)) :
    Prescribes h (Trace.flag o b) n r :=
  fun p => prescription h _ (blocks h) p le ev

theorem all_prescribed (ev : Even n) : AllForms h (Trace.flag o b) n :=
  fun C => full h _ (blocks h) ev (leftOnly _ C)

end MainResult
end
end CasselsRelations.Arith
