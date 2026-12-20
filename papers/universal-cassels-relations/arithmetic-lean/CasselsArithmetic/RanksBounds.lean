module

public import CasselsArithmetic.RanksLinear
public import CasselsArithmetic.ScalarFormDimension
public import CasselsArithmetic.ScalarFormSequence
public import CasselsArithmetic.DomainFilters
public import CasselsArithmetic.StatementIntersections

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace Ranks
open Module LinearMap Classical Primes CasselsRelations.Frame
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

open Atlas MainResult Statement
section
variable {I P : Type} [Fintype I] [Fintype P] {b : I → Row} {D : ℕ} {o : Old P}
    {g : Closure} {τ : Places} (t : Data o b D g τ)

/-- The second test makes the signed subspace part of the radical.
The exact sequence gives this subspace at least half the total dimension. -/
theorem half {u : I → F} (hu : u ∈ (Trace.flag o b).J₀) :
    2 * finrank F (range (Φ t u)) ≤ finrank F (V t) := by
  obtain ⟨_,s⟩ := Flexible.indexing t.adm
  obtain ⟨n,_,p,A,L,_,ip,_,_,_,ij,e,_,z⟩ := ScalarForm.sequence t s
  obtain ⟨m,i,v,_⟩ := ScalarForm.dimension t s ip ij e z
  have w : Domain.K t ≤ ker (Φ t u) := by
    intro x hx
    rw [mem_ker]
    exact LinearMap.ext (Domain.vanishKV t hu x hx)
  have k := Submodule.finrank_mono w
  have q := (Φ t u).finrank_range_add_finrank_ker
  omega
end

open Atlas MainResult Statement
variable {I : Type} [Fintype I] {x y : I → ℤ} {d : ℕ}
    (h : Paper.Input x y d) (j : I)
local notation "O" => Paper.old h
local notation "A₀" => Trace.flag (Paper.old h) (Paper.rows x y)
local notation "L" => Paper.setup h j
local notation "U" => I → F

/-- A fixed pure dimension and the rank of a fixed combination of forms. -/
def atRank (u : U) (s k : ℕ) : Set ℕ :=
  {m | ∃ a : Admissible O m, finrank F (V (twist L a)) = s ∧
    finrank F (range (Φ (twist L a) u)) = k}

/-- The rank test uses only the integer input and two successive squareclass tests. -/
def permitted (x y : I → ℤ) (u : U) (s k : ℕ) : Prop :=
  Even s ∧ Even k ∧ k ≤ s ∧
    (SquareTest.middle (Paper.rows x y) Paper.five u → 2*k ≤ s) ∧
    (SquareTest.last (Paper.rows x y) Paper.five u → k = 0)

theorem necessary {u : U} {s k : ℕ} (e : (atRank h j u s k).Nonempty) :
    permitted x y u s k := by
  obtain ⟨m,a,rfl,rfl⟩ := e
  let t := twist L a
  refine ⟨Statement.even t, even_rank _ (Statement.alternating t u) (fun _ _ => Atlas.phi_symm t u _ _),
    ?_,fun b => half t ((Statement.tests h u).2.1.mpr b),?_⟩
  · have v := (Φ t u).finrank_range_add_finrank_ker
    change finrank F (range (Φ t u)) ≤ finrank F (V t)
    omega
  · intro b
    have c := (Statement.tests h u).2.2.mpr b
    rw [← (Statement.intersections h j).2.2,Statement.mem_across] at c
    have y : Φ t u = 0 := mem_ker.mp ((Statement.kernel t u).mpr (c m a trivial))
    change finrank F (range (Φ t u)) = 0
    simp [y]

end Ranks
end
end CasselsRelations.Arith
