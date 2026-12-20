module

public import CasselsArithmetic.StatementAcross

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Statement
open Primes CasselsRelations.Frame Atlas MainResult Module LinearMap
variable {I : Type} [Fintype I] {x y : I → ℤ} {d : ℕ}
    (h : Paper.Input x y d) (j : I)
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
local notation "O" => Paper.old h
local notation "A₀" => Trace.flag (Paper.old h) (Paper.rows x y)
local notation "L" => Paper.setup h j
local notation "U" => I → F

/-- The first assertion of Theorem 1.2. All relations are detected
simultaneously on each of infinitely many twists. -/
theorem simultaneous {n r : ℕ} (le : r ≤ n) (ev : Even (n-r))
    (a₁ : Fintype.card I - finrank F (A₀).J ≤ n.choose 2)
    (a₂ : finrank F (A₀).J - finrank F (A₀).J₀ ≤ n*r)
    (a₃ : finrank F (A₀).J₀ - finrank F (A₀).J₁ ≤ r.choose 2) :
    Set.Infinite {m | ∃ a : Admissible O m, finrank F (V (twist L a)) = n+r ∧
      ker (Φ (twist L a)) = (A₀).J₁} := by
  apply (MainResult.simultaneous L le ev (by simpa using a₁) a₂ a₃).mono
  rintro m ⟨a,k,f⟩
  exact ⟨a,(size _ _).mp k,Submodule.ext fun u => (kernel _ u).trans (f u)⟩

/-- Second assertion of Theorem 1.2 in the basis supplied by the construction.
The special case that J equals J₁ makes this the full universal quotient. -/
theorem all_forms {s : ℕ} (e : Even s) (C : (U ⧸ (A₀).J) →ₗ[F] Alt s) :
    Set.Infinite {m | ∃ (a : Admissible O m) (f : Vec s ≃ₗ[F] V (twist L a)),
      ∀ u x y, Φ (twist L a) u (f x) (f y) = (C ((A₀).J.mkQ u)).val x y} := by
  apply (Paper.all_forms h j e C).mono
  rintro m ⟨a,f,g⟩
  exact ⟨a,linearize _ f,fun u x y => g u x y⟩

end Statement
end
end CasselsRelations.Arith
