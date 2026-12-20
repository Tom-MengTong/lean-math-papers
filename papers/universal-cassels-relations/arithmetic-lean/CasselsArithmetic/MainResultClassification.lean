module

public import CasselsArithmetic.MainResultWitness
public import CasselsArithmetic.FlexibleLaw

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MainResult
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Atlas Module LinearMap

variable (h : ListData o b g τ)
local notation "U" => I → F
local notation "A₀" => Trace.flag o b
local notation "T₀" => actual o b h.ref g τ

/-- Theorem 1.1. The three universal quantifiers run over the
prescribed squarefree progression, with no frame conditions. -/
theorem classification (u : U) :
    (Failures h 2 u = ∅ ↔ u ∈ (A₀).J₀) ∧
    (Failures h 2 u = ∅ ∧ Failures h 4 u = ∅ ↔ u ∈ (A₀).J₁) ∧
    ((∀ D (a : Admissible o D), Rel (twist h a) u) ↔ u ∈ (A₀).J₁) := by
  have atTwo : Failures h 2 u = ∅ ↔ u ∈ (A₀).J₀ := by
    constructor
    · exact fun p => Classical.byContradiction fun n => (two h u n).nonempty.ne_empty p
    intro k
    apply Set.eq_empty_of_forall_notMem
    rintro D ⟨a,m,w⟩
    exact w (Flexible.plane _ u k m)
  have atAll (p : ∀ D (a : Admissible o D), Rel (twist h a) u) (d) :
      Failures h d u = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro D ⟨a,_,w⟩
    exact w (p D a)
  have tests (p : Failures h 2 u = ∅) (q : Failures h 4 u = ∅) : u ∈ (A₀).J₁ := by
    by_contra z
    exact (four h u (atTwo.mp p) z).nonempty.ne_empty q
  have all (p : u ∈ (A₀).J₁) (D) (a : Admissible o D) :=
    Flexible.universal (twist h a) u p
  exact ⟨atTwo,⟨fun p => tests p.1 p.2,fun p => ⟨atAll (all p) 2,atAll (all p) 4⟩⟩,
    ⟨fun p => tests (atAll p 2) (atAll p 4),all⟩⟩

end MainResult
end
end CasselsRelations.Arith
