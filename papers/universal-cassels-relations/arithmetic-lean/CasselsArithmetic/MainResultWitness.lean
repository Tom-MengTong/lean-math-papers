module

public import CasselsArithmetic.MainResultFamily
public import CasselsArithmetic.AtlasRealize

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

theorem blocks : Realization A₀ T₀ :=
  prescribe h.cert h.support h.ref h.root τ h.lifts

/-- The witnesses are twists of the actual elliptic curves, and have
the requested pure Selmer cardinality. -/
theorem two (u : U) (e : u ∉ (A₀).J₀) : (Failures h 2 u).Infinite :=
  (detect_two (blocks h) e).mono (detects h)

theorem four (u : U) (e : u ∈ (A₀).J₀) (f : u ∉ (A₀).J₁) :
    (Failures h 4 u).Infinite :=
  (detect_four (blocks h) e f).mono (detects h)

/-- The simultaneous part of Theorem 1.2. The relation space on the
whole pure Selmer quotient is tested, with the same D for all u. -/
theorem simultaneous {n r : ℕ} (le : r ≤ n) (ev : Even (n-r))
    (a₁ : finrank F (I → F) - finrank F (A₀).J ≤ n.choose 2)
    (a₂ : finrank F (A₀).J - finrank F (A₀).J₀ ≤ n*r)
    (a₃ : finrank F (A₀).J₀ - finrank F (A₀).J₁ ≤ r.choose 2) :
    (Exact h (n+r)).Infinite :=
  (CasselsRelations.simultaneous (blocks h) le ev a₁ a₂ a₃).mono (exact_at h)

end MainResult
end
end CasselsRelations.Arith
