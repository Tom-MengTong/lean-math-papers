module

public import CasselsArithmetic.RankResultFormula
public import CasselsArithmetic.RankResultPullback
public import CasselsArithmetic.RankResultChoices
public import CasselsArithmetic.StatementPrescription

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace RankResult
open Module LinearMap Classical
open Primes CasselsRelations.Frame Atlas MainResult Module LinearMap
variable {I : Type} [Fintype I] {x y : I → ℤ} {d : ℕ}
    (h : Paper.Input x y d) (j : I)
set_option maxHeartbeats 660000
set_option synthInstance.maxHeartbeats 60000
local notation "O" => Paper.old h
local notation "A₀" => Trace.flag (Paper.old h) (Paper.rows x y)
local notation "L" => Paper.setup h j
local notation "U" => I → F

open Statement
variable {n r : ℕ}

/-- The ranks attained in a given pair of block dimensions. -/
def ranks (n r : ℕ) (u : U) (k : ℕ) : Set ℕ :=
  {m | ∃ (a : Admissible O m) (f : (Vec n × Vec r) ≃ₗ[F] V (twist L a)),
    Fits (twist L a) f ∧ finrank F (range (Φ (twist L a) u)) = k}

/-- For each element of the middle stratum, the upper bound 2r
for the rank of the sum is sharp on infinitely many twists. -/
theorem cross_sharp (le : r ≤ n) (ev : Even (n-r)) {u : U}
    (i : u ∈ (A₀).J) (e : u ∉ (A₀).J₀) :
    (ranks h j n r u (2*r)).Infinite := by
  let z : (A₀).J := ⟨u,i⟩
  obtain ⟨p,k⟩ := cross_choice (A₀) (z:=z) e le
  apply (prescribe h j le ev p).mono
  rintro m ⟨a,f,q,_,w,_⟩
  refine ⟨a,f,q,?_⟩
  have sym : ∀ x y, Φ (twist L a) u x y = Φ (twist L a) u y x :=
    fun _ _ => Atlas.phi_symm _ _ _ _
  have d := limits f (Φ (twist L a) u) (p.cross z) sym (w z)
  rw [k] at d
  simp only [Vec,finrank_pi,Fintype.card_fin] at d
  exact le_antisymm (d.2.trans (by omega)) d.1

/-- Every even rank at most r occurs on the last stratum. -/
theorem quotient_sharp (le : r ≤ n) (ev : Even (n-r)) {u : U}
    (i : u ∈ (A₀).J₀) (e : u ∉ (A₀).J₁)
    {k : ℕ} (hk : k ≤ r) (ek : Even k) :
    (ranks h j n r u k).Infinite := by
  let z : (A₀).J₀ := ⟨u,i⟩
  obtain ⟨p,d⟩ := right_choice (A₀) (z:=z) (n:=n) e hk ek
  apply (prescribe h j le ev p).mono
  rintro m ⟨a,f,q,_,_,w⟩
  exact ⟨a,f,q,(quotient f (Φ (twist L a) u) (p.right z).val
    (fun v a x y => w z x y v a)).trans d⟩

end RankResult
end
end CasselsRelations.Arith
