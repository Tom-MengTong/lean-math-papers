module

public import CasselsArithmetic.StatementLifts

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

/-- Proposition 4.2. The argument of each map really belongs to
its stated subquotient, and the last two equalities quantify over
all representatives of the quotient vectors in these coordinates. -/
theorem prescribe {n r : ℕ} (le : r ≤ n) (ev : Even (n-r)) (p : Choices (A₀) n r) :
    Set.Infinite {m | ∃ (a : Admissible O m) (f : (Vec n × Vec r) ≃ₗ[F] V (twist L a)),
      Fits (twist L a) f ∧
      (∀ (u : U) (x y : Vec n), Φ (twist L a) u (f (x,0)) (f (y,0)) = (p.left u).val x y) ∧
      (∀ (u : (A₀).J) (x z : Vec n) (y : Vec r),
        Φ (twist L a) u.val (f (x,0)) (f (z,y)) = p.cross u x y) ∧
      (∀ (u : (A₀).J₀) (x y : Vec r) (v w : Vec n),
        Φ (twist L a) u.val (f (v,x)) (f (w,y)) = (p.right u).val x y)} := by
  apply (Paper.prescribe h j le ev p).mono
  rintro m ⟨a,k⟩
  obtain ⟨f,d,c⟩ := coordinates _ p k
  exact ⟨a,f,d,c.1,cross _ p f c,descends _ p f c⟩

end Statement
end
end CasselsRelations.Arith
