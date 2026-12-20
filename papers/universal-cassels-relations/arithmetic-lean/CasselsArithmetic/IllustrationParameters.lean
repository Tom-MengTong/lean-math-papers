module

public import CasselsArithmetic.IllustrationSupport
public import CasselsArithmetic.PaperFamily
public import CasselsArithmetic.PaperUnit

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Illustration
open Primes CasselsRelations.Frame SquareTest
variable {rs : List Row} {d : ℕ} {g : Closure}
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 42000

def xs (rs : List Row) (i : Index rs) := (rs.get i).x
def ys (rs : List Row) (i : Index rs) := (rs.get i).y
variable (c : Certificate rs d)

theorem row_data (c : Certificate rs d) (i : Index rs) : Certified (rs.get i) d :=
  c.parameters _ (List.get_mem _ _)

include c in
theorem regime : Paper.Input (xs rs) (ys rs) d := by
  apply Paper.input
  · intro i
    have a := row_data c i
    exact ⟨a.primitive,a.unit10,a.evenY,fun p hp v => (a.atN p hp v).2,
      fun p hp v => (a.atW p hp v).2⟩
  exact c.mod40

def oldData (c : Certificate rs d) := Paper.old (regime c)

theorem all_primes (i : Index rs) : covered (oldData c) (rs.get i) :=
  Paper.cover (regime c) i

local notation "O" => oldData c
local notation "A₀" => Trace.flag (oldData c) rs.get

theorem first (u : Coeff rs) : u ∈ (A₀).J ↔ u ∈ CasselsRelations.line rs :=
  (first_iff (o := O) (row_data c) (all_primes c) u).trans
    ((norms_iff u).trans ((c.norm _).trans (CasselsRelations.line_iff u).symm))

theorem second (u : Coeff rs) : u ∈ (A₀).J₀ ↔ u ∈ CasselsRelations.line rs :=
  (middle_iff Paper.five_sq (o := O) (row_data c) (all_primes c) u).trans
    ((oriented_iff Paper.five u).trans
      (((c.flag _ (root Paper.five) (by rw [← pow_two,square_root Paper.five_sq]) u).2.1)))

theorem third (u : Coeff rs) : u ∈ (A₀).J₁ ↔ u ∈ CasselsRelations.line rs :=
  (last_iff Paper.five_sq (o := O) (row_data c) (all_primes c) u).trans
    ((final_iff Paper.five u).trans
      (((c.flag _ (root Paper.five) (by rw [← pow_two,square_root Paper.five_sq]) u).2.2)))

theorem flags : A₀ = sameLine rs := by
  have f : (A₀).J = CasselsRelations.line rs := Submodule.ext (first c)
  have v : (A₀).J₀ = CasselsRelations.line rs := Submodule.ext (second c)
  have q : (A₀).J₁ = CasselsRelations.line rs := Submodule.ext (third c)
  have fix (B : Flag (Coeff rs)) (e : B.J = CasselsRelations.line rs)
      (w : B.J₀ = CasselsRelations.line rs) (z : B.J₁ = CasselsRelations.line rs) :
      B = sameLine rs := by
    cases B
    dsimp at e w z
    subst_vars
    rfl
  exact fix _ f v q

end Illustration
end
end CasselsRelations.Arith
